"""Unordered tilted search on bounded examples and public-size arithmetic.

Run with python3 -m experiments.tilted_unordered. The only input to
search is the product and public settings. The 2,048-bit section computes
parameters only, with no row or table construction.
"""

from collections import Counter
from math import gcd, isqrt, prod

from experiments.collision_sign_orbits import FixedBasePowers
from experiments.projected_collision_rows import bracketing_rows
from experiments.tilted_trace_band import exact
from scripts.factor import primes_through


def parameters(m, P):
    K = isqrt((160*m - 1)//3) + 1
    L = 24*m*m
    W = 151*K*P//(1000*L)
    H = (W + 1)//2 + 1
    assert 480*m < (K + 1)*(9*K + 1)
    assert 151*K*P < 1000*L*(2*H - 1)
    return K, L, H


def search(n, m=35, P=1 << 14, *, merge=True):
    """Check all retained rows and signs without early stopping."""
    if not P*P <= 2*n < 2*P*P or m <= 1 or gcd(n, 12*m) != 1 or gcd(m, 24) != 1:
        raise ValueError("outside the public size or coprimality conditions")
    K, L, H = parameters(m, P)
    work = Counter(roots=1, inverses=4, setup_gcds=2, lane_gcds=m-1)
    inv12, inv24, invn = pow(12, -1, m), pow(24, -1, m*m), pow(n, -1, 12*m)
    powers = FixedBasePowers(n)
    cache = {}

    def trace(e):
        e = abs(e)
        if e not in cache:
            cache[e] = (powers.get(e)+powers.get(-e)) % n
        return cache[e]

    babies = [2]
    if H > 1:
        v = trace(L)
        babies.append(v)
        for _ in range(2, H):
            babies.append((v*babies[-1] - babies[-2]) % n)
            work["recurrences"] += 1
    rows, found, weights = {}, set(), {}
    for j in range(1, m):
        if gcd(j, m) != 1:
            continue
        work["units"] += 1
        inverse = pow(j, -1, m*m)
        work["inverses"] += 1
        if merge and j > n*inverse % m:
            continue
        key = j*j % m
        if key not in weights:
            s = (12*((key+1)*inv12 % m)-1)*invn % (12*m)
            (a, e), _, steps = bracketing_rows(40*s - 39, 480*m, K)
            t, rem = divmod(e+39*a, 40)
            assert rem == 0 and 0 < a <= K and (K+1)*abs(e) <= 480*m
            assert (t*n-a*key) % m == 0 and (a+t*n) % 12 == 0
            weights[key] = a, t
            work["cf_steps"] += steps
        a, t = weights[key]
        U = max(a*n+t*P*P, a*P*P+t*n)
        r0, b = a*j + t*n*inverse, a+t*n
        r = (b+24*((r0-b)*inv24 % (m*m))) % L
        C = r + L*((U-P*r)//(P*L) - (H-1))
        giant = trace(b-C)
        rows[j] = a, t, C, giant
        for i, baby in enumerate(babies):
            g = gcd(giant-baby, n)
            work["gcd_pairs"] += 1
            if 1 < g < n:
                found.add(g)
            elif g == n:
                exact(n, a, t, C+L*i, work, found)
                if i:
                    exact(n, a, t, C-L*i, work, found)
    work.update(rows=len(rows), table_length=H, power_squares=powers.squares,
                power_products=powers.products, directions=len(weights),
                cofactor_divisions=len(found))
    return sorted(found | {n//f for f in found}), work, rows, babies


def replay(n, m, P, p, q, rows):
    """Verify coverage after discovery, including the larger-first case."""
    if p % m > q % m:
        p, q = q, p
    a, t, C, _ = rows[p % m]
    K, L, H = parameters(m, P)
    U = max(a*n+t*P*P, a*P*P+t*n)
    T = a*p+t*q
    index, rem = divmod(T-C, L)
    assert rem == 0 and abs(index) < H
    assert 0 <= 1000*(U-P*T) <= 151*K*P*P
    return index


def main():
    n, m, P = 134870101, 35, 1 << 14
    pair, work, rows, babies = search(n, m, P)
    assert pair == [8363, 16127] and replay(n, m, P, *pair, rows) == 2
    assert rows[27] == (33, 27, 699192, 12719701)
    assert gcd(rows[27][3]-babies[2], n) == 16127
    print("Example factors", pair, "row 27", rows[27], "babies", babies)
    print("Example work", dict(work))

    primes = [p for p in primes_through(P-1) if p >= P//2]
    sample = primes[::len(primes)//24][:24]
    inputs = [(p, q) for p in sample for q in sample if p <= q and 2*p*q >= P*P]
    print("Sample", len(inputs), "products including", sum(p == q for p, q in inputs), "squares")
    for merge in (False, True):
        total = Counter()
        for p, q in inputs:
            factors, work, rows, _ = search(p*q, m, P, merge=merge)
            assert factors == sorted({p, q})
            replay(p*q, m, P, p, q, rows)
            total.update(work)
        print("Merged" if merge else "Full", dict(total))

    modulus = prod(primes_through(307))//6
    K, _, H = parameters(modulus, 2**1024)
    limit = 7*2**409
    assert 2*H+2*modulus-3 < limit == 2**206*(7*2**203)
    print("Large cutoff", K, "height", H, "order limit", limit)


if __name__ == "__main__":
    main()
