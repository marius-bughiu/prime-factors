"""Count and replay a sieve with and without merging identical public records.

Run with python3 -m experiments.tilted_residues. The two comparison arms
choose the same weights and the same sieve for every input. Factor pairs
are used only to generate inputs and check the returned answers.
"""

from collections import Counter
from math import gcd

from experiments.tilted_trace_band import exact, layout
from scripts.factor import primes_through


def local_table(r):
    squares = {i*i % r for i in range(r)}
    other = {0} | (set(range(r)) - squares)
    size, eta, keep = min((len(kept), shift, kept) for shift in range(r)
                          for kept in [squares | {(j+shift) % r for j in other}])
    assert 4*size == 3*r + (-1)**((r-1)//2)
    return squares, eta, keep


def run(n, merge):
    m, r = 65, 13
    work = Counter()
    _, L, H, rows = layout(n, m, True, work)
    squares, eta, keep = local_table(r)
    T = (2*H-1 + r-1 + r-1)//r
    # Sieve failures retain one whole period. All other residues keep T.
    babies = {x: pow(2, L*x, n) for x in range(T*r) if x < r or x % r in keep}
    work['babies'] = len(babies)
    data = list(rows.values())
    if merge:
        work['insertions'] = len(data)
        data = list(dict.fromkeys(data))
    work['records'] = len(data)
    found = set()
    for a, t, center in data:
        C = center-L*(H-1)
        D, rem = divmod(C*C-4*a*t*n, m*m)
        assert not rem and (a % r == 0) == (C % r == 0)
        if a % r:
            inv = pow(48*C, -1, r)
            shift = (D*inv + (0 if inv in squares else eta)) % r
            chunks = [0]
        else:
            shift = 0
            chunks = range(0, T*r, r)
        for offset in chunks:
            giant = pow(2, a+t*n-C+L*(shift-offset), n)
            work['giants'] += 1
            acc = 1
            for key in babies.values():
                acc = acc*(giant-key) % n
            work['pairs'] += len(babies)
            d = gcd(acc, n)
            work['gcds'] += 1
            if 1 < d < n:
                found.add(d)
            elif d == n:
                for x, key in babies.items():
                    work['fallback_gcds'] += 1
                    g = gcd(giant-key, n)
                    if 1 < g < n:
                        found.add(g)
                    elif g == n:
                        exact(n, a, t, C+L*(offset+x-shift), work, found)
    return sorted(found | {n//f for f in found}), work, rows


def main():
    primes = primes_through(400100)
    small = [p for p in primes if 250000 < p < 250200]
    large = [p for p in primes if 399900 < p < 400100]
    costs = [Counter(), Counter()]
    for p in small:
        for q in large:
            n = p*q
            for merge in (False, True):
                result, cost, rows = run(n, merge)
                assert result == [p, q]
                costs[merge].update(cost)
                if n == 100000949779:
                    record = rows[p % 65]
                    assert [j for j in rows if rows[j] == record] == [23, 36]
                    assert record == (55, 35, 27750120)
                    print(n, 'merged', merge, cost)
    print(len(small)*len(large), 'products')
    for merge, cost in enumerate(costs):
        print('merged', bool(merge), cost)


if __name__ == '__main__':
    main()
