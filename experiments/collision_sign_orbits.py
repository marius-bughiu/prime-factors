"""Verify giant powers and translated baby indices for the fixed 105-lane modulus.

Run with python3 -m experiments.collision_sign_orbits.
"""

from collections import Counter, defaultdict
from math import gcd, isqrt
from statistics import median
from time import perf_counter_ns

from experiments.projected_collision_rows import bracketing_rows, centered


N = 16_000_580_003
M = 105
PERIOD = M*M
PRIMES = (3, 5, 7)
CAP = 10
WIDTH = 1252


def costs(exponents, joins):
    """Scalar squares, scalar products, fixed-base table squares, fixed-base products."""
    sizes = [abs(e).bit_length() for e in exponents if e]
    ones = [bin(abs(e)).count("1") for e in exponents if e]
    squares = sum(size-1 for size in sizes)
    products = sum(weight-1 for weight in ones) + joins
    table = sum(max((abs(e).bit_length()-1 for e in exponents if sign*e > 0), default=0)
                for sign in (-1, 1))
    return squares, products, table, products


def public_rows(n=N):
    lanes = defaultdict(list)
    for j in range(1, M):
        if gcd(j, M) == 1:
            lanes[j*j % M].append(j)
    inverse_n = pow(n, -1, M)
    classes, polynomials = [], {}
    for square, group in sorted(lanes.items()):
        (a, t), _, _ = bracketing_rows(square*inverse_n % M, M, CAP)
        common = a+t*n
        intercepts = {}
        for j in group:
            w, rem = divmod(n*t-a*j*j, M)
            if rem:
                raise ValueError(f"Nonintegral projected row on lane {j}")
            _, b, c, _ = centered(n, M, j, WIDTH, (a, w))
            polynomials[j] = a, b, c
            intercepts[j] = M*b-2*a*j
            if common+intercepts[j] != c*PERIOD + b*M*(1-j) + a*(1-j)**2:
                raise ValueError(f"Incorrect centered giant on lane {j}")
        classes.append((common, intercepts))
    return classes, polynomials


def crt_projectors():
    return [(PERIOD//(r*r)) * pow(PERIOD//(r*r), -1, r*r) for r in PRIMES]


def local_components(intercept, projectors):
    residues = [intercept*projector % PERIOD for projector in projectors]
    return [v-PERIOD if 2*v >= PERIOD else v for v in residues]


def sign_index(j, reference):
    return sum(1 << i for i, r in enumerate(PRIMES) if j % r == reference % r)


def check_giant_costs():
    inverse_base = pow(2, -1, N)

    def power(e):
        return pow(2 if e >= 0 else inverse_base, abs(e), N)

    classes, _ = public_rows()
    projectors = crt_projectors()
    direct, shared, signed = [], [], []
    joins = Counter()
    shifts = Counter()
    changed = 0
    witness = None
    for common, intercepts in classes:
        reference = min(intercepts)
        components = local_components(intercepts[reference], projectors)
        seed = common - sum(components)
        signed.append(seed)
        orbit = [power(seed)]
        for component in components:
            signed.append(2*component)
            multiplier = power(2*component)
            joins["signed"] += len(orbit)
            orbit += [value*multiplier % N for value in orbit]
        shared.append(common)
        common_power = power(common)
        signs_seen = set()
        for j, intercept in intercepts.items():
            index = sign_index(j, reference)
            signs_seen.add(index)
            representative = sum(c if index & (1 << i) else -c for i, c in enumerate(components))
            z, rem = divmod(representative-intercept, PERIOD)
            if rem:
                raise ValueError(f"The signed lift fails modulo {PERIOD} on lane {j}")
            shifts[z] += 1
            giant = common+intercept
            direct.append(giant)
            shared.append(intercept)
            joins["shared"] += 1
            old = power(giant)
            new = orbit[index]
            if old != common_power*power(intercept) % N or new != power(common+representative):
                raise ValueError(f"Incorrect power assembly on lane {j}")
            if new != old*power(z*PERIOD) % N:
                raise ValueError(f"The baby-index shift fails on lane {j}")
            changed += old != new
            if j == 11:
                i = -34
                witness = (giant, common+representative, z, gcd(old-power(i*PERIOD), N),
                           gcd(new-power(i*PERIOD), N), gcd(new-power((i+z)*PERIOD), N))
        if signs_seen != set(range(1 << len(PRIMES))):
            raise ValueError("A local sign pattern was omitted")

    measured = [costs(direct, 0), costs(shared, joins["shared"]), costs(signed, joins["signed"])]
    totals = [(sq+mul, setup+fixed) for sq, mul, setup, fixed in measured]
    if totals != [(2548, 963), (1079, 459), (645, 311)]:
        raise ValueError(f"Unexpected operation totals {totals}")
    if shifts != {-1: 5, 0: 35, 1: 8} or changed != 13:
        raise ValueError(f"Unexpected centered-to-signed shifts {shifts}")
    if witness != (16_000_580_150, 16_000_591_175, 1, 160001, 1, 160001):
        raise ValueError(f"Unexpected translated gcd witness {witness}")
    print("Giant generation for 48 lanes, 6 square classes, one shared inverse of base 2")
    print("Method       Scalar squares  Products   Table squares  Products")
    for method, (squares, products, setup, fixed) in zip(("Direct", "Shared H", "Signed CRT"), measured):
        print(f"{method:<12} {squares:14}  {products:8}   {setup:13}  {fixed:8}")
    print("Repeated exponents are charged each time. Signed CRT includes the 42 subset products.")
    print("Three small-modulus inverses set up the CRT projectors.")
    print(f"Baby-index shifts {dict(sorted(shifts.items()))} extend a shared interval by {max(shifts)-min(shifts)}.")
    print(f"Keeping the centered table takes {changed} correction products if both baby strides are available.")
    print("Lane 11 gives gcd 160001 at centered index -34 and signed index -33. The unshifted signed gcd is 1.")


class FixedBasePowers:
    """Binary tables for the fixed base 2 and its inverse modulo the control product."""

    def __init__(self, n=N):
        self.modulus = n
        self.tables = ([2], [pow(2, -1, n)])
        self.squares = 0
        self.products = 0

    def get(self, exponent):
        if exponent == 0:
            return 1
        table = self.tables[exponent < 0]
        exponent = abs(exponent)
        while len(table) < exponent.bit_length():
            table.append(table[-1]*table[-1] % self.modulus)
            self.squares += 1
        bit = exponent & -exponent
        result = table[bit.bit_length()-1]
        exponent -= bit
        while exponent:
            bit = exponent & -exponent
            result = result*table[bit.bit_length()-1] % self.modulus
            self.products += 1
            exponent -= bit
        return result


def giant_table(classes, signed, powers):
    giants, shifts, joins = {}, {}, 0
    projectors = crt_projectors() if signed else []
    for common, intercepts in classes:
        if not signed:
            for j, intercept in intercepts.items():
                giants[j] = powers.get(common+intercept)
                shifts[j] = 0
            continue
        reference = min(intercepts)
        components = local_components(intercepts[reference], projectors)
        orbit = [powers.get(common-sum(components))]
        for component in components:
            multiplier = powers.get(2*component)
            joins += len(orbit)
            orbit += [value*multiplier % powers.modulus for value in orbit]
        for j, intercept in intercepts.items():
            index = sign_index(j, reference)
            representative = sum(c if index & (1 << i) else -c for i, c in enumerate(components))
            shift, rem = divmod(representative-intercept, PERIOD)
            if rem:
                raise ValueError(f"Incorrect CRT translation on lane {j}")
            giants[j], shifts[j] = orbit[index], shift
    return giants, shifts, joins


def equal_power_factors(n, lane, polynomial, index):
    """Test the integer weighted sum when the two powers agree modulo the whole product."""
    a, b, c = polynomial
    t, remainder = divmod(PERIOD*c-M*lane*b+a*lane*lane, n)
    if remainder:
        raise ValueError("The quadratic does not encode an integral weight")
    total = PERIOD*index-(M*b-2*a*lane)
    delta = total*total-4*a*t*n
    if delta < 0:
        return set()
    root = isqrt(delta)
    factors = set()
    if root*root == delta:
        for numerator in (total-root, total+root):
            factor, rem = divmod(numerator, 2*a)
            if rem == 0 and 1 < factor < n and n % factor == 0:
                factors.add(factor)
    return factors


def batch_collisions(n, giants, babies, indices, shifts, polynomials):
    terminal = Counter()
    gcd_factors, exact_factors = set(), set()
    fallback_gcds = equal_residues = 0
    for lane, giant in giants.items():
        iterator = iter(babies)
        product = (giant-next(iterator)) % n
        for baby in iterator:
            product = product*(giant-baby) % n
        divisor = gcd(product, n)
        terminal[divisor] += 1
        if divisor == n:
            fallback_gcds += len(babies)
            for index, baby in zip(indices, babies):
                individual = gcd(giant-baby, n)
                if individual == n:
                    equal_residues += 1
                    exact_factors.update(equal_power_factors(
                        n, lane, polynomials[lane], index-shifts[lane]))
                elif individual > 1:
                    gcd_factors.add(individual)
        elif divisor > 1:
            gcd_factors.add(divisor)
    gcd_factors.update(n//d for d in tuple(gcd_factors))
    exact_factors.update(n//d for d in tuple(exact_factors))
    counts = dict(batch_products=len(giants)*(len(babies)-1), batch_gcds=len(giants),
                  saturated=terminal[n], fallback_gcds=fallback_gcds, equal_residues=equal_residues)
    return sorted(gcd_factors | exact_factors), sorted(gcd_factors), terminal, counts


def public_search(signed, n=N):
    """Search the complete public windows for this one balanced semiprime control."""
    classes, polynomials = public_rows(n)
    pmin, pmax = isqrt((n-1)//2)+1, isqrt(n)
    if pmin < M or (pmax-1)//M > WIDTH:
        raise ValueError("The fixed polynomial width does not cover every smaller-factor lane")
    height = max(c*c + b*b*WIDTH**2 + a*a*WIDTH**4 for a, b, c in polynomials.values())
    # For 0 <= x <= WIDTH, |a*x²+b*x+c|² <= 3*height. Its factor-lane label divides by p.
    radius = isqrt(3*height)//pmin
    powers = FixedBasePowers(n)
    giants, shifts, joins = giant_table(classes, signed, powers)
    giant_ops = powers.squares + powers.products + joins
    first, last = -radius + min(shifts.values()), radius + max(shifts.values())
    babies = [powers.get(PERIOD*first)]
    stride = powers.get(PERIOD)
    baby_seed_ops = powers.squares + powers.products + joins - giant_ops
    for _ in range(first, last):
        babies.append(babies[-1]*stride % n)

    factors, gcd_only, terminal, counts = batch_collisions(
        n, giants, babies, range(first, last+1), shifts, polynomials)
    counts.update(giants=giant_ops, baby_powers=baby_seed_ops, rolling=len(babies)-1)
    return dict(factors=factors, gcd_factors=gcd_only, terminal_gcds=terminal,
                counts=counts, first=first, last=last, radius=radius,
                height=height, pmin=pmin, pmax=pmax, giants=giants, shifts=shifts, babies=babies,
                polynomials=polynomials)


def verify_search(direct, signed):
    if direct["factors"] != signed["factors"] or len(direct["factors"]) != 2:
        raise ValueError("The complete windows did not recover the same two factors")
    p, q = direct["factors"]
    if p*q != N or q > 2*p or any(f % d == 0 for f in (p, q) for d in range(2, isqrt(f)+1)):
        raise ValueError("Returned factors failed the product, balance, or primality check")
    for j, centered_giant in direct["giants"].items():
        offset = direct["first"] + signed["shifts"][j] - signed["first"]
        if not 0 <= offset <= len(signed["babies"])-len(direct["babies"]):
            raise ValueError(f"Signed window omits a translated label for lane {j}")
        for index, baby in enumerate(direct["babies"]):
            old = gcd(centered_giant-baby, N)
            new = gcd(signed["giants"][j]-signed["babies"][offset+index], N)
            if old != new:
                raise ValueError(f"Translated gcd differs on lane {j} at index {index}")
    # Use the discovered smaller prime only after both searches are complete.
    x, j = divmod(p, M)
    a, b, c = direct["polynomials"][j]
    label, rem = divmod(a*x*x+b*x+c, p)
    if rem or not direct["first"] <= label <= direct["last"]:
        raise ValueError("The smaller factor's proven label is absent from the public window")
    for result in (direct, signed):
        index = label + result["shifts"][j] - result["first"]
        if gcd(result["giants"][j]-result["babies"][index], N) % p:
            raise ValueError("The recovered prime did not divide its theoretical collision")


def timing():
    classes, _ = public_rows()
    for label, operation in (("Giant generation", lambda use_signs: giant_table(classes, use_signs, FixedBasePowers())),
                             ("Complete public search", public_search)):
        samples = {False: [], True: []}
        for repeat in range(9):
            for signed in (bool(repeat % 2), not bool(repeat % 2)):
                start = perf_counter_ns()
                for _ in range(3):
                    operation(signed)
                samples[signed].append((perf_counter_ns()-start)/3_000_000)
        print(f"{label} medians were {median(samples[False]):.3f} ms centered "
              f"and {median(samples[True]):.3f} ms signed CRT")


def main():
    direct, signed = public_search(False), public_search(True)
    verify_search(direct, signed)
    print(f"Recovered {N} = {direct['factors'][0]} × {direct['factors'][1]}")
    print(f"Public smaller-factor bounds {direct['pmin']} through {direct['pmax']}, "
          f"lane coordinate at most {(direct['pmax']-1)//M} within width {WIDTH}, "
          f"maximum squared row norm {direct['height']}, centered baby radius {direct['radius']}")
    for name, result in (("Centered", direct), ("Signed CRT", signed)):
        counts = result["counts"]
        products = sum(counts[field] for field in ("giants", "baby_powers", "rolling", "batch_products"))
        print(f"{name} searched {len(result['babies'])} babies from {result['first']} to {result['last']} "
              f"with {len(result['giants'])} giants and {products} full-modulus products.")
        print(f"  Giants {counts['giants']}, baby powers {counts['baby_powers']}, rolling {counts['rolling']}, "
              f"batch products {counts['batch_products']}, batch gcds {counts['batch_gcds']}, "
              f"saturated {counts['saturated']}, fallback gcds {counts['fallback_gcds']}, "
              f"equal residues {counts['equal_residues']}.")
    print("Both setups test 104 lane gcds modulo 105 and take 49 small inverses for the centered rows.")
    check_giant_costs()
    timing()


if __name__ == "__main__":
    main()
