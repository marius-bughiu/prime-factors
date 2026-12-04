"""Compare scalar and CRT generation of vertex-sieved giants on the fixed 105 control.

Shift each row's quadratic image to start at zero for squares and one for
nonsquares modulo seven. The baby window is then shared by all the rows.
For a row with slope a, parameter t and intercept B, let v be the vertex.
The lift D = B - m²v satisfies D² = 4atN modulo 7³, since
B² - 4atN = m²(b² - 4ac) and B = -2aj modulo 7. Its sign modulo
7 determines D modulo 7³ here, as the root is a unit. The adjusted
intercept D + m²η therefore depends on the local sign modulo 7 alone
at this component. The other components are unchanged modulo 3² and 5².

Run with python3 -m experiments.collision_vertex_orbits.
"""

from collections import Counter
from math import gcd, isqrt
from statistics import median
from time import perf_counter_ns

from experiments.collision_sign_orbits import (
    batch_collisions,
    FixedBasePowers, M, N, PERIOD, WIDTH, public_rows, public_search, sign_index,
)


LIFT = 7*PERIOD
LOCAL_MODULI = (9, 25, 343)


def center(value):
    return (value + LIFT//2) % LIFT - LIFT//2


def vertex_plan(n=N):
    squares = {i*i % 7 for i in range(7)}
    nonsquares = {3*s % 7 for s in squares}
    unions = [squares | {(s+eta) % 7 for s in nonsquares} for eta in range(7)]
    eta_negative = min(range(7), key=lambda eta: len(unions[eta]))
    allowed = unions[eta_negative]
    classes, rows = public_rows(n)
    inverses = {u: pow(u, -1, 7) for u in range(1, 7)}
    shifted_classes, shifts = [], {}
    for common, intercepts in classes:
        shifted = {}
        for j, intercept in intercepts.items():
            a, b, c = rows[j]
            if a % 7 == 0:
                raise ValueError(f"Lane {j} has no invertible quadratic coefficient modulo seven")
            vertex = (4*a*c-b*b)*inverses[4*a*j % 7] % 7
            eta = 0 if a*j % 7 in squares else eta_negative
            shifted[j] = center(intercept + PERIOD*((eta-vertex) % 7))
            shifts[j] = (shifted[j]-intercept)//PERIOD
        shifted_classes.append((common, shifted))
    return shifted_classes, shifts, rows, allowed


def build_giants(classes, powers, signed):
    giants, corrections = {}, {}
    recentered = Counter()
    joins = 0
    for common, intercepts in classes:
        if not signed:
            for j, intercept in intercepts.items():
                giants[j] = powers.get(common+intercept)
            continue
        ref = min(intercepts)
        patterns = {j: 7 ^ sign_index(j, ref) for j in intercepts}
        by_pattern = {pattern: j for j, pattern in patterns.items()}
        base = intercepts[ref]
        toggles = [center(intercepts[by_pattern[1 << i]]-base) for i in range(3)]
        orbit = [powers.get(common+base)]
        for toggle in toggles:
            multiplier = powers.get(toggle)
            joins += len(orbit)
            orbit += [value*multiplier % powers.modulus for value in orbit]
        for j, pattern in patterns.items():
            raw = base + sum(v for i, v in enumerate(toggles) if pattern & (1 << i))
            k, remainder = divmod(intercepts[j]-raw, LIFT)
            if remainder:
                raise ValueError(f"Incorrect CRT orbit on lane {j}")
            value = orbit[pattern]
            recentered[k] += 1
            if k:
                if k not in corrections:
                    corrections[k] = powers.get(k*LIFT)
                value = value*corrections[k] % powers.modulus
                joins += 1
            giants[j] = value
    return giants, joins, recentered


def vertex_search(signed, n=N):
    classes, shifts, rows, allowed = vertex_plan(n)
    pmin = isqrt((n-1)//2)+1
    if pmin < M or (isqrt(n)-1)//M > WIDTH:
        raise ValueError("The fixed polynomial width does not cover every smaller-factor lane")
    height = max(c*c + b*b*WIDTH**2 + a*a*WIDTH**4 for a, b, c in rows.values())
    radius = isqrt(3*height)//pmin
    first, last = -radius+min(shifts.values()), radius+max(shifts.values())
    indices = [i for i in range(first, last+1) if i % 7 in allowed]

    powers = FixedBasePowers(n)
    giants, joins, recentered = build_giants(classes, powers, signed)
    giant_ops = powers.squares+powers.products+joins
    babies = [powers.get(indices[0]*PERIOD)]
    step = powers.get(PERIOD)
    strides = {1: step, 2: step*step % n}
    baby_ops = powers.squares+powers.products+joins-giant_ops+1
    for i, j in zip(indices, indices[1:]):
        babies.append(babies[-1]*strides[j-i] % n)

    factors, gcd_only, terminal, counts = batch_collisions(n, giants, babies, indices, shifts, rows)
    counts.update(giants=giant_ops, baby_powers=baby_ops, rolling=len(babies)-1)
    return dict(factors=factors, gcd_factors=gcd_only, counts=counts, indices=indices, babies=babies,
                first=first, last=last, radius=radius, giants=giants, shifts=shifts,
                classes=classes, allowed=allowed, rows=rows, recentered=recentered, terminal_gcds=terminal)


def verify(scalar, signed, unsieved):
    if scalar["giants"] != signed["giants"] or scalar["babies"] != signed["babies"]:
        raise ValueError("Scalar and CRT tables differ")
    if scalar["factors"] != signed["factors"] or scalar["factors"] != unsieved["factors"]:
        raise ValueError("The searches recovered different factors")
    p, q = scalar["factors"]
    if p*q != N or q > 2*p or any(f % d == 0 for f in (p, q) for d in range(2, isqrt(f)+1)):
        raise ValueError("Invalid balanced prime factorization")
    if scalar["allowed"] != {0, 1, 2, 4, 6} or signed["recentered"] != {-1: 11, 0: 25, 1: 12}:
        raise ValueError("Unexpected quadratic image or CRT correction counts")
    for common, intercepts in scalar["classes"]:
        for j, intercept in intercepts.items():
            a, b, c = scalar["rows"][j]
            t, remainder = divmod(common-a, N)
            eta = 0 if a*j % 7 in {1, 2, 4} else 1
            root = intercept-PERIOD*eta
            if remainder or (root*root-4*a*t*N) % 343:
                raise ValueError(f"Invalid square root lifted modulo 343 on lane {j}")
            inv_j = pow(j, -1, 7)
            shift = scalar["shifts"][j]
            image = {((a*x*x+b*x+c)*inv_j+shift) % 7 for x in range(7)}
            if not image <= scalar["allowed"]:
                raise ValueError(f"The common sieve misses row values on lane {j}")
        for prime, modulus in zip((3, 5, 7), LOCAL_MODULI):
            values = {}
            for j, value in intercepts.items():
                local = j % prime
                if values.setdefault(local, value % modulus) != value % modulus:
                    raise ValueError(f"Local sign fails at {prime} on lane {j}")
            if len(values) != 2:
                raise ValueError("The class did not contain both local signs")
    # Check actual labels only after all the public searches have finished.
    indexed = dict(zip(scalar["indices"], scalar["babies"]))
    for factor in (p, q):
        x, j = divmod(factor, M)
        a, b, c = scalar["rows"][j]
        label, rem = divmod(a*x*x+b*x+c, factor)
        shifted_label = label+scalar["shifts"][j]
        if rem or shifted_label not in indexed:
            raise ValueError(f"The true shifted label is missing for {factor}")
        if gcd(scalar["giants"][j]-indexed[shifted_label], N) % factor:
            raise ValueError(f"Invalid shifted collision on lane {j}")


def main():
    methods = (("Centered", lambda: public_search(False)), ("Signed", lambda: public_search(True)),
               ("Vertex scalar", lambda: vertex_search(False)), ("Vertex CRT", lambda: vertex_search(True)))
    results = [run() for _, run in methods]
    verify(results[2], results[3], results[0])
    samples = [[] for _ in methods]
    for repeat in range(9):
        for i in range(len(methods)):
            k = (repeat+i) % len(methods)
            start = perf_counter_ns()
            for _ in range(3):
                methods[k][1]()
            samples[k].append((perf_counter_ns()-start)/3_000_000)
    print("Fixed product 16000580003, 48 giants, base 2, one base inversion per run")
    print("Method           Babies   Giants  Baby setup  Rolling   Batch  Total products  Gcds  Median ms")
    for (name, _), result, times in zip(methods, results, samples):
        c = result["counts"]
        total = sum(c[f] for f in ("giants", "baby_powers", "rolling", "batch_products"))
        print(f"{name:<15} {len(result['babies']):7} {c['giants']:8} {c['baby_powers']:11} "
              f"{c['rolling']:8} {c['batch_products']:7} {total:15} {c['batch_gcds']+c['fallback_gcds']:5} "
              f"{median(times):10.3f}")
    result = results[3]
    print(f"Vertex window {result['first']} through {result['last']} retains residues {sorted(result['allowed'])}.")
    print(f"CRT corrections modulo 77175 {dict(sorted(result['recentered'].items()))}.")
    print(f"Vertex searches recovered {result['factors']} with {result['counts']['saturated']} saturated batches.")
    print(f"Terminal gcd frequencies {dict(sorted(result['terminal_gcds'].items()))}.")


if __name__ == "__main__":
    main()
