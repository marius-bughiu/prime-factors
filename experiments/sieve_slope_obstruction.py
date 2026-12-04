"""Finite slope and label-width checks for moduli 105 and 1547.

Run with python3 -m experiments.sieve_slope_obstruction. The two prime
factors in the width control only identify their lanes after the census.
"""

from collections import Counter
from fractions import Fraction
from math import ceil, floor, gcd, isqrt

from experiments.gap_coverage import primes_through
from experiments.projected_collision_rows import bracketing_rows, centered
from experiments.translated_image_runs import prime


N = 903_042_877_286_993


def minima(s, m, cap):
    """Compare the public convergent with exhaustive minima, also requiring 7∤a."""
    rows = []
    for a in range(1, cap+1):
        # The signed representative nearest zero is unique for odd m.
        t = (a*s + m//2) % m - m//2
        rows.append((abs(t), a, t))
    rows.sort()
    restricted = [row for row in rows if row[1] % 7]
    assert rows[0][0] < rows[1][0] and restricted[0][0] < restricted[1][0]
    best, _, _ = bracketing_rows(s, m, cap)
    assert best == rows[0][1:]
    return best, restricted[0][1:]


def square_cosets(m, cap):
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    squares = {u*u % m for u in units}
    seen = set()
    for n in units:
        if n in seen:
            continue
        residues = {n*u % m for u in squares}
        slopes = {u*pow(n, -1, m) % m for u in squares}
        # In a unit group modulo its squares every coset equals its inverse.
        assert residues == slopes and seen.isdisjoint(residues)
        seen.update(residues)
        yield n, residues, {s: minima(s, m, cap) for s in slopes}
    assert seen == set(units)


def small_census():
    global_sets = {}
    local_counts = Counter()
    print("m=105  coset  classes admitting 3 / 5 / 7 (out of six)")
    for rep, residues, rows in square_cosets(105, 10):
        masks = [tuple(r for r in (3, 5, 7) if a % r) for (a, _), _ in rows.values()]
        available = tuple(r for r in (3, 5, 7) if all(r in mask for mask in masks))
        for n in residues:
            global_sets[n] = available
        for mask in masks:
            local_counts[mask] += len(residues)
        print(f"       {rep:5}  {tuple(sum(r in mask for mask in masks) for r in (3, 5, 7))}")
    assert Counter(global_sets.values()) == {(): 24, (7,): 24}
    assert all((7 in mask) == (n % 5 in (2, 3)) for n, mask in global_sets.items())
    assert local_counts == {(3, 5, 7): 84, (5, 7): 96, (3, 7): 72, (3, 5): 36}
    primes = primes_through(160_099)
    products = [p*q for p in primes if 100_000 < p < 100_200 for q in primes if q > 159_900]
    eligible = sum(7 in global_sets[n % 105] for n in products)
    assert (eligible, len(products)) == (125, 255)
    print("All-class prime sets", dict(Counter(global_sets.values())))
    print("Individual-class prime sets", dict(sorted(local_counts.items())))
    print(f"Cohort: 7 usable on all rows for {eligible}/{len(products)} products.")


def width_control(rows, m, cap):
    pmin, pmax = isqrt((N-1)//2)+1, isqrt(N)
    j = 1
    first = pmin + (j-pmin) % m
    last = pmax - (pmax-j) % m
    s = j*j*pow(N, -1, m) % m
    d = m//7
    assert (first, last, s) == (21_249_593, 30_050_476, 1327)
    assert s % d == 1 and s != 1
    # t=a+hD, with h nonzero if 7∤a. If t>0 then t>a; if t<0
    # the endpoint slope a-t*N/(first*last) is at least a-t.
    lower = Fraction((last-first)*(d-2*cap), m*m)
    stronger = Fraction((last-first)*d, m*m)
    print(f"Lane 1 ranges from {first} to {last}, inclusive. All 7-unit widths ≥ {lower};")
    print(f"using t=a+h·221 sharpens the lower bound to {stronger}.")
    widths = []
    for a, t in rows[s]:
        w, rem = divmod(N*t-a*j*j, m)
        assert not rem
        _, b, c, _ = centered(N, m, j, (pmax-j)//m, (a, w))
        intercept = m*b-2*a*j

        def label(value):
            return (a*value+intercept + Fraction(t*N, value))/(m*m)

        endpoints = [label(first), label(last)]
        for endpoint, value in zip(endpoints, (first, last)):
            x = (value-j)//m
            assert endpoint == Fraction(a*x*x+b*x+c, value)
        # The derivative has the sign of a*u²-t*N. Both endpoints
        # have the same strict sign, and that numerator increases in u.
        assert (a*first*first-t*N)*(a*last*last-t*N) > 0
        low, high = sorted(endpoints)
        span = high-low
        labels = floor(high)-ceil(low)+1
        widths.append((span, labels))
        print(f"  (a,t)=({a},{t}), endpoints {endpoints[0]}, {endpoints[1]}:")
        print(f"    width {span} ({float(span):.6f}), {labels} integer labels in envelope.")
    assert widths == [(Fraction(6808329872009025, 638560384456268), 11),
                      (Fraction(698901579070482611, 638560384456268), 1094)]
    assert widths[0][0] < lower < stronger < widths[1][0]


def large_census():
    m, cap = 1547, 39
    summary = []
    selected = None
    print("m=1547  coset  optimal 7|a / forced |t|>38 / forced |t|>39")
    for rep, residues, rows in square_cosets(m, cap):
        assert len(rows) == 144
        blocked = {s: pair for s, pair in rows.items() if pair[0][0] % 7 == 0}
        errors = [abs(t) for _, (_, t) in blocked.values()]
        counts = len(blocked), sum(v > 38 for v in errors), sum(v > 39 for v in errors)
        summary.append(counts)
        print(f"        {rep:5}  {counts}")
        if N % m in residues:
            selected = rows
            assert (rep, min(errors), max(errors)) == (1, 46, 188)
            print("  All degenerate slopes: slope / optimal (a,t) / best with 7∤a")
            for s, (best, forced) in sorted(blocked.items()):
                print(f"    {s:4}  {best}  {forced}")
    assert summary == [(15, 15, 15), (16, 10, 10), (26, 18, 16), (21, 16, 14),
                       (21, 16, 14), (16, 10, 10), (26, 18, 16), (15, 15, 15)]
    assert selected is not None and 2*cap*(m-1)**2 < N
    width_control(selected, m, cap)

    # The known primes enter only after every public slope and the width are checked.
    p, q = 30_011_801, 30_089_593
    assert p*q == N and prime(p) and prime(q)
    for f, expected in ((p, (1, 1327, (36, -185))), (q, (443, 443, (38, -183)))):
        lane = f % m
        slope = lane*lane*pow(N, -1, m) % m
        best, forced = selected[slope]
        assert (lane, slope, forced) == expected and best == (7, 7)
        print(f"Factor {f} on lane {lane}: slope {slope}, optimum {best}, best 7-unit {forced}.")


if __name__ == "__main__":
    small_census()
    large_census()
