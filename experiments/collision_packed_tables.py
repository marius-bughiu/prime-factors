"""Compare complete direct and packed-polynomial batches on the fixed 255-product cohort.

All methods use identical translated giants, baby indices and joint 3/5/7
masks. Timings exclude operation instrumentation. Packed integer products
are reported separately from products of individual residues modulo N.
"""

from collections import Counter, defaultdict
from contextlib import contextmanager
from itertools import chain, combinations
from math import gcd, isqrt
from statistics import median
from time import perf_counter_ns

from experiments import wide_modulus as poly
from experiments.collision_residue_tables import PRIMES, image_mask, residue_lifts
from experiments.collision_sign_orbits import (
    CAP, M, PERIOD, WIDTH, FixedBasePowers, equal_power_factors, giant_table, public_rows,
)
from experiments.collision_vertex_cohort import verify_products
from experiments.projected_collision_rows import bracketing_rows
from scripts.factor import primes_through


def prepare(n, layout):
    period, lifts = layout
    classes, rows = public_rows(n)
    pmin = isqrt((n-1)//2)+1
    if pmin < M or (isqrt(n)-1)//M > WIDTH:
        raise ValueError("The fixed smaller-factor width does not cover this product")
    height = max(c*c+b*b*WIDTH**2+a*a*WIDTH**4 for a,b,c in rows.values())
    radius = isqrt(3*height)//pmin
    powers = FixedBasePowers(n)
    giants, shifts, joins = giant_table(classes, True, powers)
    first, last = -radius+min(shifts.values()), radius+max(shifts.values())
    value, stride = powers.get(first*PERIOD), powers.get(PERIOD)
    buckets = [[] for _ in range(period)]
    indices = [range(first+(r-first)%period, last+1, period) for r in range(period)]
    for i in range(first,last+1):
        if i != first:
            value = value*stride % n
        buckets[i%period].append(value)
    setup = Counter()
    groups, by_residue, selected = defaultdict(list), defaultdict(list), {}
    for j in giants:
        mask = (1 << period)-1
        for p, lift in lifts.items():
            mask &= lift[image_mask(p,j,rows[j],shifts[j],setup)]
        groups[mask].append(j)
    for mask, lanes in groups.items():
        residues = [r for r in range(period) if mask & (1 << r)]
        for r in residues:
            by_residue[r].extend(lanes)
        for j in lanes:
            selected[j] = residues
    return dict(n=n, rows=rows, giants=giants, shifts=shifts, indices=indices, buckets=buckets,
                groups=groups, by_residue=by_residue, selected=selected,
                power_products=powers.squares+powers.products+joins+last-first)


@contextmanager
def observe_backend(work):
    """Count the unmodified backend's operations in a separate replay."""
    multiply, remainder = poly.multiply, poly.monic_remainder

    def counted_multiply(f, g, n):
        if f and g:
            length = len(f)+len(g)-1
            byte_width = max(1, ((min(len(f),len(g))*(n-1)**2).bit_length()+7)//8)
            work[work["phase"]+"_packed"] += 1
            work["packed_reductions"] += length
            work["packed_bytes"] += byte_width*(len(f)+len(g)+length)
            work["peak_operand_bytes"] = max(work["peak_operand_bytes"], byte_width*max(len(f),len(g)))
        return multiply(f,g,n)

    def counted_remainder(f, g, n):
        if len(f) >= len(g):
            if len(g) == 2:
                # The backend executes a coefficient update even at the initial zero.
                work["scalar_products"] += len(f)
                work["other_reductions"] += len(f)
            else:
                length, inv_len = len(f)-len(g)+1, 1
                while inv_len < length:
                    size = min(2*inv_len, length)
                    work["other_reductions"] += min(size,min(len(g),size)+inv_len-1)+1
                    inv_len = size
                work["other_reductions"] += len(g)-1
        return remainder(f,g,n)

    poly.multiply, poly.monic_remainder = counted_multiply, counted_remainder
    try:
        yield
    finally:
        poly.multiply, poly.monic_remainder = multiply, remainder


def direct(data, work, reuse=False):
    out = {}
    for lanes in data["groups"].values():
        buckets = [data["buckets"][r] for r in data["selected"][lanes[0]]]
        pairs = sum(map(len,buckets))
        cache = {}
        for j in lanes:
            g = data["giants"][j]
            if reuse and g in cache:
                out[j] = cache[g]
                continue
            values = chain.from_iterable(buckets)
            acc = (g-next(values)) % data["n"]
            for baby in values:
                acc = acc*(g-baby) % data["n"]
            out[j] = acc
            if reuse:
                cache[g] = acc
            work["scalar_products"] += pairs-1
            work["other_reductions"] += pairs
    return out


def atomic_direct(data, work):
    """Reuse the same local giant/bucket evaluations as the polynomial methods."""
    out = {}
    for r, lanes in data["by_residue"].items():
        cache = {}
        babies = data["buckets"][r]
        for j in lanes:
            g = data["giants"][j]
            if g not in cache:
                values = iter(babies)
                acc = (g-next(values)) % data["n"]
                for baby in values:
                    acc = acc*(g-baby) % data["n"]
                cache[g] = acc
                work["scalar_products"] += len(babies)-1
                work["other_reductions"] += len(babies)
            if j in out:
                out[j] = out[j]*cache[g] % data["n"]
                work["scalar_products"] += 1
                work["other_reductions"] += 1
            else:
                out[j] = cache[g]
    return out


class Evaluator:
    def __init__(self, data, work):
        self.data, self.work, self.n = data, work, data["n"]
        self.root_cache, self.tree_cache = {}, {}

    def roots(self, mask):
        """Share atomic polynomials and dyadic partial products across common lane masks."""
        if mask not in self.root_cache:
            low = (mask & -mask).bit_length()-1
            high = mask.bit_length()-1
            if low == high:
                self.work["phase"] = "roots"
                baby = self.data["buckets"][low]
                self.work["root_leaves"] += len(baby)
                self.work["other_reductions"] += len(baby)
                value = poly.product_tree(baby,self.n)[-1][0]
            else:
                power = (low^high).bit_length()-1
                cut = (high >> power) << power
                left_mask = mask & ((1 << cut)-1)
                left, right = self.roots(left_mask), self.roots(mask-left_mask)
                self.work["phase"] = "roots"
                value = poly.multiply(left,right,self.n)
            self.root_cache[mask] = value
        return self.root_cache[mask]

    def evaluate(self, polynomial, lanes, horner):
        points = tuple(dict.fromkeys(self.data["giants"][j] for j in lanes))
        if horner:
            # The leading coefficient is one. Start from g+c[d-1], avoiding
            # two unnecessary multiplications in the generic linear remainder.
            tail = polynomial[-3::-1] if len(polynomial)>2 else ()
            values = []
            for g in points:
                v = (g+polynomial[-2]) % self.n
                for coefficient in tail:
                    v = (v*g+coefficient) % self.n
                values.append(v)
            self.work["scalar_products"] += len(points)*len(tail)
            self.work["other_reductions"] += len(points)*(len(tail)+1)
        elif len(points) == 1:
            self.work["phase"] = "evaluation"
            self.work["other_reductions"] += 1
            g = points[0]
            values = [poly.monic_remainder(polynomial,[(-g)%self.n,1],self.n)[0]]
        else:
            if points not in self.tree_cache:
                self.work["phase"] = "points"
                self.work["point_leaves"] += len(points)
                self.work["other_reductions"] += len(points)
                self.tree_cache[points] = poly.product_tree(points,self.n)
            self.work["phase"] = "evaluation"
            values = poly.values_on_tree(polynomial,self.tree_cache[points],self.n)
        return dict(zip(points,values))


def packed(data, work, method):
    evaluator = Evaluator(data,work)
    products = {}
    if method == "common mask":
        for mask, lanes in data["groups"].items():
            values = evaluator.evaluate(evaluator.roots(mask),lanes,False)
            for j in lanes:
                products[j] = values[data["giants"][j]]
    else:
        for r, lanes in data["by_residue"].items():
            values = evaluator.evaluate(evaluator.roots(1 << r),lanes,method=="atomic Horner")
            for j in lanes:
                value = values[data["giants"][j]]
                if j in products:
                    products[j] = products[j]*value % data["n"]
                    work["scalar_products"] += 1
                    work["other_reductions"] += 1
                else:
                    products[j] = value
    return products


def resolve(data, products):
    n = data["n"]
    factors, gcd_only = set(), set()
    counts = Counter()
    for j, value in products.items():
        counts["terminal_gcds"] += 1
        cut = gcd(value,n)
        if cut == n:
            counts["saturated"] += 1
            for r in data["selected"][j]:
                for index, baby in zip(data["indices"][r],data["buckets"][r]):
                    counts["fallback_gcds"] += 1
                    d = gcd(data["giants"][j]-baby,n)
                    if d == n:
                        counts["equal_tests"] += 1
                        factors.update(equal_power_factors(n,j,data["rows"][j],index-data["shifts"][j]))
                    elif d > 1:
                        gcd_only.add(d)
        elif cut > 1:
            gcd_only.add(cut)
    factors.update(gcd_only)
    factors.update(n//d for d in tuple(factors))
    counts["gcd_splits"] = bool(gcd_only)
    return sorted(factors),counts


def predicted_groups(residue):
    """Classify unit lanes using only the product residue and projected directions."""
    groups = defaultdict(list)
    for j in range(1,M):
        if gcd(j,M)!=1:
            continue
        (a,t), _, _ = bracketing_rows(j*j*pow(residue,-1,M)%M,M,CAP)
        local = []
        for r in PRIMES:
            if a%r:
                local.append(j%r)
            else:
                if t%r:
                    raise ValueError(f"{residue}: inconsistent projected slope")
                local.append((a//r*j+t//r*residue*pow(j,-1,r))%r)
        groups[(a,t,*local)].append(j)
    for key, lanes in groups.items():
        a = key[0]
        for j,k in combinations(lanes,2):
            # A nontrivial reciprocal pair gives a nonconstant affine image
            # when the slope carries exactly one factor of the changed prime.
            if any((j-k)%r and a%(r*r)==0 for r in PRIMES):
                raise ValueError(f"{residue}: deficient affine rank on lanes {j,k}")
    return {frozenset(lanes) for lanes in groups.values()}


def verify_symbolic_keys(data, baseline, factors, predicted):
    """Explain shared keys and check lane-aware recovery outside all timed runs."""
    n = data["n"]
    groups = defaultdict(list)
    exact_by_power = defaultdict(set)
    coeffs, stats = {}, Counter()
    for j, (a,b,c) in data["rows"].items():
        t, rem = divmod(PERIOD*c-M*j*b+a*j*j, n)
        if rem:
            raise ValueError(f"{n}: lane {j} has nonintegral slope")
        shift = data["shifts"][j]
        exponent = a+t*n+M*b-2*a*j+PERIOD*shift
        giant = data["giants"][j]
        mask = tuple(data["selected"][j])
        exact_by_power[giant].add(exponent)
        inv = pow(j,-1,M)
        coeffs[j] = tuple(x%M for x in (a*inv,b*inv,c*inv+shift))
        groups[(exponent,a,t,mask)].append(j)
    if any(len(values)!=1 for values in exact_by_power.values()):
        raise ValueError(f"{n}: giant power collision across unequal integer exponents")
    exponent_masks = {(exponent,mask) for exponent,_,_,mask in groups}
    if len(exponent_masks) != len(groups):
        raise ValueError(f"{n}: identical exponent and mask require different integer recovery checks")
    if {frozenset(js) for js in groups.values()}!=predicted:
        raise ValueError(f"{n}: exact arithmetic and product-residue lane partitions disagree")
    sign = 1
    for r in PRIMES:
        sign *= 1 if pow(n,(r-1)//2,r)==1 else -1
    if len(groups) != (32 if sign==-1 else 44):
        raise ValueError(f"{n}: unexpected number of distinct keys for Jacobi sign {sign}")
    stats["cross-mask exponent pairs"] = len(groups)-len(exact_by_power)
    for (_,a,t,_), js in groups.items():
        for j,k in combinations(js,2):
            changed = [r for r in PRIMES if (j-k)%r]
            if len(changed)!=1:
                raise ValueError(f"{n}: lanes {j,k} differ on {changed}")
            r = changed[0]
            reciprocal = (a//r*j*k-t//r*n)%r==0
            if a%r or t%r or not reciprocal or not (a//r%r and t//r%r):
                raise ValueError(f"{n}: missing reciprocal partner on lanes {j,k}")
            if not (data["rows"][j][1]%r and data["rows"][k][1]%r):
                raise ValueError(f"{n}: affine image does not fill the changed component")
            aa,bb,cc = coeffs[j]
            dd,ee,ff = coeffs[k]
            if coeffs[j]==coeffs[k]:
                raise ValueError(f"{n}: unexpected identical global coefficient triple")
            for ell in PRIMES:
                if ell==r:
                    continue
                delta = ((k-j)//ell)*pow(M//ell,-1,ell)%ell
                if any(x%ell for x in (aa-dd,2*aa*delta+bb-ee,aa*delta**2+bb*delta+cc-ff)):
                    raise ValueError(f"{n}: local translated quadratics disagree modulo {ell}")
            stats[f"changed mod {r}"] += 1
            stats["different square orbits"] += (j*j-k*k)%M!=0
    representatives = {js[0]:baseline[js[0]] for js in groups.values()}
    reduced, counts = resolve(data,representatives)
    if reduced!=factors:
        raise ValueError(f"{n}: combining recovery equations lost a factor")
    return stats, counts


def main():
    primes = primes_through(160100)
    smaller = [p for p in primes if 100000<p<100200]
    larger = [q for q in primes if 159900<q<160100]
    layout = residue_lifts(PRIMES)
    predictions = {r:predicted_groups(r) for r in range(M) if gcd(r,M)==1}
    plain = ("direct","mask reuse","atomic direct")
    packed_methods = ("atomic Horner","atomic tree","common mask")
    methods = plain+packed_methods
    totals, timings = defaultdict(Counter), defaultdict(list)
    setup_times, results, total_gcds = [], [], Counter()
    setup_products = 0
    sizes = defaultdict(list)
    earlier, key_counts = Counter(), Counter()
    symbolic, reduced_gcds = Counter(), Counter()
    for p in smaller:
        for q in larger:
            n = p*q
            start = perf_counter_ns()
            data = prepare(n,layout)
            setup_ns = perf_counter_ns()-start
            setup_times.append(setup_ns)
            setup_products += data["power_products"]
            sizes["atomic roots"].extend(len(data["buckets"][r]) for r in data["by_residue"])
            sizes["atomic giant targets"].extend(
                len({data["giants"][j] for j in lanes}) for lanes in data["by_residue"].values())
            key_counts[sum(len({data["giants"][j] for j in js}) for js in data["groups"].values())] += 1
            for lanes in data["groups"].values():
                sizes["common roots"].append(sum(len(data["buckets"][r]) for r in data["selected"][lanes[0]]))
                sizes["common giant targets"].append(len({data["giants"][j] for j in lanes}))
            runs, resolutions = {}, {}
            for offset in range(len(methods)):
                name = methods[(len(results)+offset)%len(methods)]
                start = perf_counter_ns()
                work = Counter()
                if name in ("direct","mask reuse"):
                    runs[name] = direct(data,work,reuse=(name=="mask reuse"))
                elif name=="atomic direct":
                    runs[name] = atomic_direct(data,work)
                else:
                    runs[name] = packed(data,work,name)
                found, resolutions[name] = resolve(data,runs[name])
                timings[name].append(setup_ns+perf_counter_ns()-start)
                if found != [p,q]:
                    raise ValueError(f"{n}: unresolved pair using {name}")
                if name in plain:
                    totals[name].update(work)
            for name in methods[1:]:
                earlier[name] += timings[name][-1] < timings["direct"][-1]
                if runs[name] != runs["direct"] or resolutions[name] != resolutions["direct"]:
                    raise ValueError(f"{n}: incompatible terminal products or recovery with {name}")
                if name in plain:
                    continue
                work = Counter()
                with observe_backend(work):
                    replay = packed(data,work,name)
                if replay != runs["direct"]:
                    raise ValueError(f"{n}: instrumented backend returned different residues")
                work.pop("phase",None)
                peak = work.pop("peak_operand_bytes",0)
                totals[name]["peak_operand_bytes"] = max(peak,totals[name]["peak_operand_bytes"])
                totals[name].update(work)
            total_gcds.update(resolutions["direct"])
            sharing, reduced = verify_symbolic_keys(data,runs["direct"],found,predictions[n%M])
            symbolic.update(sharing)
            reduced_gcds.update(reduced)
            results.append((n,found))
    if len(results) != 255 or setup_products != 244004 or key_counts != {32:128,44:127}:
        raise ValueError(f"Unexpected fixed cohort, shared setup, or giant keys {key_counts}")
    if total_gcds != dict(terminal_gcds=12240,gcd_splits=237,saturated=122,fallback_gcds=29447,equal_tests=83):
        raise ValueError(f"Unexpected recovery counts: {total_gcds}")
    if symbolic != {"cross-mask exponent pairs":1, "changed mod 3":760, "changed mod 5":1532,
                    "changed mod 7":264, "different square orbits":1024}:
        raise ValueError(f"Unexpected symbolic-sharing census: {symbolic}")
    if reduced_gcds != dict(terminal_gcds=9684,gcd_splits=237,saturated=83,fallback_gcds=19915,equal_tests=55):
        raise ValueError(f"Unexpected recovery after symbolic deduplication: {reduced_gcds}")
    fields = ("scalar_products","roots_packed","points_packed","evaluation_packed","packed_reductions")
    expected = {
        "direct": (2540286,0,0,0,0), "mask reuse": (1943470,0,0,0,0),
        "atomic direct": (2040601,0,0,0,0), "atomic Horner": (2040601,136462,0,0,578763),
        "atomic tree": (1079718,136462,288692,1068472,5714310),
        "common mask": (1044124,322309,2644,46674,12030174),
    }
    for method, counts in expected.items():
        observed = tuple(totals[method][field] for field in fields)
        if observed != counts:
            raise ValueError(f"{method}: observed {observed}, expected {counts}")
    verify_products(results,proof_name="packed-residue-tables-255.lean")
    print(f"255 certified products. Shared power setup {setup_products:,} modular products; "
          f"median shared preparation {median(setup_times)/1e6:.3f} ms.")
    print("Method           Scalar N-products   Packed: root / points / remainder   Extracted coeffs "
          "  Other reductions   Encoded MiB  Peak operand B  Median ms")
    for name in methods:
        w=totals[name]
        print(f"{name:<16} {w['scalar_products']:17,} {w['roots_packed']:11,} {w['points_packed']:9,} "
              f"{w['evaluation_packed']:11,} {w['packed_reductions']:17,} {w['other_reductions']:18,} "
              f"{w['packed_bytes']/2**20:12.1f} {w['peak_operand_bytes']:15,} {median(timings[name])/1e6:10.3f}")
    print("Sizes (min/median/max): " + ", ".join(
        f"{key}={min(values)}/{median(values):g}/{max(values)}" for key,values in sizes.items()))
    print(f"Distinct giant/mask keys among 48 lanes, by cohort frequency: {dict(sorted(key_counts.items()))}.")
    print(f"Shared exact exponents and sieve images: {dict(symbolic)}. "
          "All 128 Jacobi-negative products have 32 keys and all 127 Jacobi-positive products have 44.")
    print(f"Recovery once per (exponent,a,t,mask): {dict(reduced_gcds)}.")
    print(f"Timing wins vs uncached direct in 255 paired scans: {dict(earlier)}")
    print(f"Same terminal product at every lane: {dict(total_gcds)}.")
    print("Packed traffic is the total encoded byte widths of two operands and the result. "
          "Timings include aligned residue buckets, all products and saturation recovery, "
          "excluding the separate instrumented replay and the final Lean certificate.")
    print("A crossover experiment would need increasing polynomial degrees and distinct giant targets "
          "per reusable table; the present fixed cohort has a median of one common-mask target.")


if __name__ == "__main__":
    main()
