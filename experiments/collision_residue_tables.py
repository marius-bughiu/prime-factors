"""Price lane-specific baby-table views on the fixed 255-product collision cohort.

Each view search builds the powers used by its unsieved control. Atomic buckets
modulo 7 or 105 provide the local quadratic images required by each lane.
The scan finishes all 48 terminal gcds, including individual gcds and integer
quadratic recovery wherever a batch saturates. Run with
python3 -m experiments.collision_residue_tables.
"""

from collections import Counter, defaultdict
from itertools import chain, product
from math import isqrt, prod
from statistics import median
from time import perf_counter_ns

from experiments.collision_sign_orbits import (
    M, PERIOD, WIDTH, FixedBasePowers, batch_collisions, giant_table, public_rows, public_search,
)
from experiments.collision_vertex_cohort import usable_at_seven, verify_products
from experiments.collision_vertex_orbits import vertex_search
from scripts.factor import primes_through


PRIMES = (3, 5, 7)
INVERSES = {p: tuple(pow(j, -1, p) if j else 0 for j in range(p)) for p in PRIMES}
PRODUCT_FIELDS = ("giants", "baby_powers", "rolling", "batch_products")


class BucketView:
    """Repeatable iteration of selected residue buckets without copying their entries."""

    def __init__(self, buckets, residues):
        self.buckets = tuple(buckets[r] for r in residues)
        self.length = sum(len(bucket) for bucket in self.buckets)

    def __iter__(self):
        return chain.from_iterable(self.buckets)

    def __len__(self):
        return self.length


def residue_lifts(moduli):
    """Expand a mask at one prime to the atomic residue positions modulo their product."""
    period = prod(moduli)
    expansions = {}
    for p in moduli:
        columns = [0]*p
        for r in range(period):
            columns[r % p] |= 1 << r
        table = [0]*(1 << p)
        for mask in range(1, len(table)):
            bit = mask & -mask
            table[mask] = table[mask-bit] | columns[bit.bit_length()-1]
        expansions[p] = table
    return period, expansions


def image_mask(p, lane, row, shift, setup):
    a, b, c = row
    if a % p == 0 and b % p:
        setup["affine_lanes"] += 1
        return (1 << p)-1
    inverse = INVERSES[p][lane % p]
    value = (c*inverse+shift) % p
    if a % p == 0:
        setup["small_products"] += 1
        setup["constant_lanes"] += 1
        return 1 << value
    setup[f"quadratic_{p}"] += 1
    setup["small_products"] += 3
    setup["difference_updates"] += 2*p-3
    delta = (a+b)*inverse % p
    acceleration = (a+a)*inverse % p
    mask = 1 << value
    for step in range(p-1):
        value = (value+delta) % p
        mask |= 1 << value
        if step < p-2:
            delta = (delta+acceleration) % p
    return mask


def table_search(signed, n, layout):
    period, lifts = layout
    classes, rows = public_rows(n)
    pmin, pmax = isqrt((n-1)//2)+1, isqrt(n)
    if pmin < M or (pmax-1)//M > WIDTH:
        raise ValueError("The fixed smaller-factor width does not cover this product")
    height = max(c*c+b*b*WIDTH**2+a*a*WIDTH**4 for a, b, c in rows.values())
    radius = isqrt(3*height)//pmin
    powers = FixedBasePowers(n)
    giants, shifts, joins = giant_table(classes, signed, powers)
    counts = Counter(giants=powers.squares+powers.products+joins)
    first, last = -radius+min(shifts.values()), radius+max(shifts.values())
    value, stride = powers.get(first*PERIOD), powers.get(PERIOD)
    counts["baby_powers"] = powers.squares+powers.products+joins-counts["giants"]
    counts["rolling"] = last-first
    indices = [range(first+(r-first) % period, last+1, period) for r in range(period)]
    buckets = [[] for _ in range(period)]
    for i in range(first, last+1):
        if i != first:
            value = value*stride % n
        buckets[i % period].append(value)
    counts["baby_entries"] = last-first+1
    by_mask = defaultdict(dict)
    for lane, giant in giants.items():
        mask = (1 << period)-1
        for p, expand in lifts.items():
            local = image_mask(p, lane, rows[lane], shifts[lane], counts)
            mask &= expand[local]
        by_mask[mask][lane] = giant
    counts["mask_intersections"] = len(giants)*len(lifts)
    counts["views"] = len(by_mask)
    counts["shifted_lanes"] = sum(z != 0 for z in shifts.values())
    factors, gcd_only = set(), set()
    for mask, group in by_mask.items():
        residues = []
        while mask:
            bit = mask & -mask
            residues.append(bit.bit_length()-1)
            mask -= bit
        counts["bucket_links"] += 2*len(residues)
        baby_view, index_view = BucketView(buckets, residues), BucketView(indices, residues)
        found, from_gcd, _, work = batch_collisions(n, group, baby_view, index_view, shifts, rows)
        counts.update(work)
        factors.update(found)
        gcd_only.update(from_gcd)
    return dict(counts=counts, factors=sorted(factors), gcd_factors=sorted(gcd_only))


def products(counts):
    return sum(counts[k] for k in PRODUCT_FIELDS)


def validate_small_images(layout):
    """Independently replay every local coefficient, lane and translation at these primes."""
    period, lifts = layout
    for p, expand in lifts.items():
        for mask, expanded in enumerate(expand):
            if any(bool(expanded & (1 << r)) != bool(mask & (1 << (r % p))) for r in range(period)):
                raise ValueError(f"Incorrect lifting table at {p}")
        for a,b,c,shift in product(range(p), repeat=4):
            for lane in range(1,p):
                observed = image_mask(p, lane, (a,b,c), shift, Counter())
                direct = {((a*x*x+b*x+c)*INVERSES[p][lane]+shift) % p for x in range(p)}
                if observed != sum(1 << v for v in direct):
                    raise ValueError(f"Incorrect image at {p} for {(a,b,c,lane,shift)}")


def main():
    primes = primes_through(160100)
    smaller = [p for p in primes if 100000 < p < 100200]
    larger = [p for p in primes if 159900 < p < 160100]
    setup_start = perf_counter_ns()
    at_seven = residue_lifts((7,))
    joint = residue_lifts(PRIMES)
    static_setup = perf_counter_ns()-setup_start
    validate_small_images(joint)
    names = ("centered", "signed", "vertex/fallback", "centered views", "signed views", "joint views")
    tallies = {name: Counter() for name in names}
    by_population = defaultdict(Counter)
    results, elapsed = [], defaultdict(list)
    faster = Counter()
    for p in smaller:
        for q in larger:
            n = p*q
            calls = (
                lambda: public_search(False, n),
                lambda: public_search(True, n),
                lambda: vertex_search(True, n) if usable_at_seven(n) else public_search(True, n),
                lambda: table_search(False, n, at_seven),
                lambda: table_search(True, n, at_seven),
                lambda: table_search(True, n, joint),
            )
            runs = {}
            for offset in range(len(names)):
                i = (len(results)+offset) % len(names)
                start = perf_counter_ns()
                runs[names[i]] = calls[i]()
                elapsed[names[i]].append(perf_counter_ns()-start)
            for method in ("signed views", "joint views"):
                faster[method] += elapsed[method][-1] < elapsed["vertex/fallback"][-1]
            faster["joint vs seven"] += elapsed["joint views"][-1] < elapsed["signed views"][-1]
            for name in names:
                run, tally = runs[name], tallies[name]
                if run["factors"] != [p,q] or run["counts"]["batch_gcds"] != 48:
                    raise ValueError(f"{n}: incomplete scan or incorrect split using {name}")
                tally.update(run["counts"])
                tally["gcd_splits"] += run["gcd_factors"] == [p,q]
                tally["products"] += products(run["counts"])
            view = runs["signed views"]
            lanes = view["counts"]["quadratic_7"]
            population = by_population[lanes]
            population["inputs"] += 1
            for name in names:
                population[name] += products(runs[name]["counts"])
            if products(view["counts"]) < products(runs["vertex/fallback"]["counts"]):
                population["wins"] += 1
            if products(runs["joint views"]["counts"]) < products(view["counts"]):
                population["joint_wins"] += 1
            results.append((n, runs["joint views"]["factors"]))
    if len(results) != 255:
        raise ValueError("The fixed cohort changed")
    expected = {
        "centered": (8201136,133433,89,245), "signed": (8068388,133847,89,245),
        "vertex/fallback": (7009377,113131,89,245), "centered views": (5296630,77613,84,241),
        "signed views": (5154580,77847,84,241), "joint views": (2784290,29447,83,237),
    }
    for name in expected:
        c = tallies[name]
        observed = (c["products"],c["fallback_gcds"],c["equal_residues"],c["gcd_splits"])
        if observed != expected[name]:
            raise ValueError(f"{name}: expected {expected[name]}, measured {observed}")
    for lanes, count in ((32,66),(40,64),(48,125)):
        if any(by_population[lanes][field] != count for field in ("inputs","wins","joint_wins")):
            raise ValueError(f"Unexpected crossover for {lanes} eligible lanes")
    joint_counts = tallies["joint views"]
    setup_counts = ("baby_entries", "views", "bucket_links", "small_products", "difference_updates",
                    "shifted_lanes", "mask_intersections")
    observed_setup = tuple(joint_counts[field] for field in setup_counts)
    if observed_setup != (163263,7040,482544,84096,206176,4022,36720):
        raise ValueError(f"Unexpected joint-table setup counts {observed_setup}")
    verify_products(results, proof_name="residue-tables-255.lean")
    print("All 255 products certified. Each method used one inversion per product modulo N.")
    print("Policy             Giant    Seed  Rolling    Batch     Total  GCD batch/fallback   Equal  GCD-only")
    for name in names:
        c = tallies[name]
        print(f"{name:<16} {c['giants']:7} {c['baby_powers']:7} {c['rolling']:8} {c['batch_products']:8} "
              f"{c['products']:9} {c['batch_gcds']:8}/{c['fallback_gcds']:<8} {c['equal_residues']:5} "
              f"{c['gcd_splits']:9}")
    print("Quadratic lanes  Inputs  Vertex/fallback   Signed views   Joint views  Wins vs fallback/one prime")
    for lanes, c in sorted(by_population.items()):
        print(f"{lanes:15} {c['inputs']:7} {c['vertex/fallback']:16} {c['signed views']:14} {c['joint views']:13} {c['wins']:10}/{c['joint_wins']}")
    for name in names[-3:]:
        c = tallies[name]
        print(f"{name}: {c['baby_entries']} bucket appends, {c['views']} lane masks, "
              f"{c['bucket_links']} bucket references, {c['small_products']} small-prime products, "
              f"{c['difference_updates']} finite-difference additions/reductions and "
              f"{c['shifted_lanes']} nonzero baby-index shifts; {c['mask_intersections']} residue-mask intersections.")
    print("Timed search medians in milliseconds, one observation per input and policy, rotated order.")
    print(" ".join(f"{name}={median(elapsed[name])/1_000_000:.3f}" for name in names))
    print(f"Paired timing wins out of 255: {dict(faster)}. Fixed layouts took {static_setup/1_000_000:.3f} ms.")
    print("Fixed CRT lookup setup: 322 residue placements, 292 mask unions, 12 small-prime inverses.")
    print("The batch product multiplies differences directly. Costs for polynomial multipoint evaluation "
          "are outside this comparison.")


if __name__ == "__main__":
    main()
