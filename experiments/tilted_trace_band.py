"""Compare two product-only folded collision searches on the fixed 255-product cohort."""

from collections import Counter
from math import gcd, isqrt

from experiments.collision_sign_orbits import FixedBasePowers
from experiments.collision_vertex_cohort import verify_products
from experiments.projected_collision_rows import bracketing_rows
from scripts.factor import primes_through


def layout(n, m, tilted, work, cap=None):
    """Build every public lane, sharing slopes across identical j² modulo m."""
    if gcd(n, 6) != 1 or gcd(m, 6*n) != 1 or m < 2:
        raise ValueError('require n coprime to 6 and m>1 coprime to 6n')
    P, S = (isqrt(2*n) if cap is None else cap), isqrt(n)
    D = P-S
    L = 24*m*m
    work['setup_roots'] += 2 + int(cap is None)  # S, the coefficient cap, and optionally P
    work['preflight_gcds'] += 2
    if tilted:
        K = isqrt(36*m*P//D)
        E = P*12*m//(K+1)
        W = (K*D+E)**2//(4*K*P*L)
    else:
        span = S-(n+P-1)//P
        if span <= 0:
            raise ValueError('unshifted setup needs a positive span')
        K = isqrt(12*m*D//span)
        E = 12*m//(K+1)
        W = (K*span+E*D)//L
    H = (W+1)//2+1
    # Cap, error bound, width, half-width, plus ceil(n/P) if unshifted.
    work['setup_quotients'] += 4 if tilted else 5
    inv12 = pow(12, -1, m)
    invn = pow(n, -1, 12*m)
    inv24 = pow(24, -1, m*m)
    work['small_inverses'] += 3
    work['lane_gcds'] += m-1
    cache, rows = {}, {}
    for j in range(1, m):
        if gcd(j, m) != 1:
            continue
        key = j*j % m
        if key not in cache:
            # First form n*s by CRT, then use a single inverse modulo 12m.
            s = (12*((key+1)*inv12 % m)-1)*invn % (12*m)
            numerator, denominator = (P*s-S, P*12*m) if tilted else (s, 12*m)
            (a, e), _, steps = bracketing_rows(numerator, denominator, K)
            work['cf_steps'] += steps  # one Euclidean quotient per yielded convergent
            work['directions'] += 1
            if tilted:
                t, rem = divmod(e+S*a, P)
                if rem:
                    raise ValueError('nonintegral shifted coefficient')
                U = a*(P*S+n)+max(e*S, e*P)
                top = U//P
                work['setup_quotients'] += 2
            else:
                t = e
                top = a*S+max(t*S, t*P)
            if not (1 <= a <= K and abs(e) <= E and
                    (t*n-a*key) % m == 0 and (a+t*n) % 12 == 0):
                raise ValueError('invalid public direction')
            cache[key] = (a, t, top)
        a, t, top = cache[key]
        b = a+t*n
        residue = (a*j+t*n*pow(j, -1, m*m)) % (m*m)
        work['small_inverses'] += 1
        r = (b+24*((residue-b)*inv24 % (m*m))) % L
        C = r+L*((top-r)//L-(H-1))
        work['setup_quotients'] += 1
        rows[j] = a, t, C
    work['rows'] += len(rows)
    work['table_length'] += H
    return K, L, H, rows


def exact(n, a, t, T, work, found):
    """At a global trace equality the factor may come from either sign."""
    work['quadratics'] += 1
    disc = T*T-4*a*t*n
    if disc < 0:
        return
    work['discriminant_roots'] += 1
    d = isqrt(disc)
    if d*d != disc:
        return
    for z in (T-d, T+d):
        work['candidate_divisions'] += 1
        p, rem = divmod(z, 2*a)
        if rem or not 1 < p < n:
            continue
        work['divisibility_tests'] += 1
        if n % p == 0:
            found.add(p)
            work['exact_hits'] += 1


def search(n, m, tilted, cap=None):
    """Complete every row and charge the first failing and all fallback checks."""
    work = Counter()
    K, L, H, rows = layout(n, m, tilted, work, cap)
    powers = FixedBasePowers(n)
    work['base_inverses'] += 1
    traces = {}

    def trace(e):
        # Both signed powers are actually computed on the shared binary ladders.
        e = abs(e)
        if e not in traces:
            traces[e] = (powers.get(e)+powers.get(-e)) % n
        return traces[e]

    babies = [2]
    if H > 1:
        z = trace(L)
        babies.append(z)
        for _ in range(2, H):
            babies.append((z*babies[-1]-babies[-2]) % n)
            work['recurrences'] += 1
    found = set()
    for a, t, C in rows.values():
        giant = trace(a+t*n-C)
        acc = (giant-babies[0]) % n
        for i in range(1, H):
            acc = acc*(giant-babies[i]) % n
        work['pairs'] += H
        work['row_products'] += H-1
        d = gcd(acc, n)
        work['row_gcds'] += 1
        if 1 < d < n:
            found.add(d)
            work['proper_rows'] += 1
        if d != n:
            continue
        work['saturated_rows'] += 1
        for i, baby in enumerate(babies):
            d = gcd(giant-baby, n)
            work['fallback_gcds'] += 1
            if 1 < d < n:
                found.add(d)
                work['proper_fallbacks'] += 1
            elif d == n:
                work['equal_traces'] += 1
                exact(n, a, t, C+L*i, work, found)
                if i:
                    exact(n, a, t, C-L*i, work, found)
    work['power_squares'] += powers.squares
    work['power_products'] += powers.products
    work['distinct_traces'] += len(traces)
    work['modular_products'] += powers.squares+powers.products+work['recurrences']+work['row_products']
    work['cofactor_divisions'] += len(found)
    factors = sorted(found | {n//f for f in found})
    return factors, work, (K, L, H, rows)


def replay(n, m, p, q, layout_data):
    """Use the known pair only after the search to check that its row was present."""
    K, L, H, rows = layout_data
    a, t, C = rows[p % m]
    index, rem = divmod(a*p+t*q-C, L)
    assert 1 <= a <= K and not rem and abs(index) < H
    assert (a+t*n-C-L*index) % (p-1) == 0


def equal_width():
    """Choose prime pairs with no gap or congruence condition, using only the size promise."""
    prime_list = [p for p in primes_through((1 << 17)-1) if p >= (1 << 16)]
    # Select pairs on a deterministic grid, keeping every full-width product.
    sample = prime_list[::len(prime_list)//24][:24]
    pairs = [(p, q) for p in sample for q in sample if p <= q and p*q >= 1 << 33]
    verified = []
    assert len(pairs) == 168 and sum(p == q for p, q in pairs) == 13
    print('equal-width 34-bit inputs', len(pairs), 'including squares', sum(p == q for p,q in pairs))
    expected = {
        7: ((164016, 36420), (233686, 84438), (8127, 3130), (168, 0, 0)),
        35: ((65520, 16752), (188924, 144898), (838, 304), (161, 0, 7)),
    }
    for m, target in expected.items():
        totals = [Counter(), Counter()]
        wins = Counter()
        for p, q in pairs:
            costs = []
            for side, tilted in enumerate((False, True)):
                factors, work, data = search(p*q, m, tilted, cap=1 << 17)
                assert factors == sorted({p, q}), (p, q, m, tilted, factors)
                if tilted and m == 7:
                    verified.append((p*q, (factors[0], factors[-1])))
                replay(p*q, m, p, q, data)
                totals[side].update(work)
                costs.append(work['modular_products'])
            wins[(costs[0] > costs[1])-(costs[0] < costs[1])] += 1
        comparison = tuple(wins[i] for i in (1, 0, -1))
        actual = tuple(tuple(w[key] for w in totals)
                       for key in ('pairs', 'modular_products', 'fallback_gcds'))
        assert (*actual, comparison) == target
        print(m, 'equal-width wins/ties/losses', comparison)
        for label, w in zip(('unshifted', 'tilted'), totals):
            print(m, label, dict(w))
    verify_products(verified, 'tilted-trace-168.lean', expected_count=168)


def main():
    equal_width()
    primes = primes_through(160100)
    smaller = [p for p in primes if 100000 < p < 100200]
    larger = [q for q in primes if 159900 < q < 160100]
    cohort = [(p, q) for p in smaller for q in larger]
    assert len(cohort) == 255
    # (before, after) comparisons, full modular-product counts, fallback gcds,
    # then paired counts of fewer/equal/more modular products after tilting.
    expected = {
        5: ((551828, 141780), (739445, 226185), (78987, 23769), (255, 0, 0)),
        7: ((481752, 130050), (630378, 215429), (34009, 12920), (255, 0, 0)),
        11: ((420750, 112200), (564971, 225674), (13365, 3300), (255, 0, 0)),
        13: ((397776, 104040), (550954, 235268), (8189, 1258), (255, 0, 0)),
        17: ((363120, 93840), (536849, 255969), (3471, 506), (255, 0, 0)),
        25: ((255000, 67860), (434818, 249687), (3750, 1197), (255, 0, 0)),
        35: ((183600, 55080), (381784, 262019), (2730, 945), (255, 0, 0)),
        55: ((163200, 51000), (482442, 389733), (976, 385), (245, 0, 10)),
        77: ((153000, 45900), (627596, 550403), (700, 219), (233, 0, 22)),
    }
    for m, target in expected.items():
        totals = [Counter(), Counter()]
        lengths = [[], []]
        wins = Counter()
        for p, q in cohort:
            n = p*q
            counts = []
            for side, tilted in enumerate((False, True)):
                factors, work, data = search(n, m, tilted)
                assert factors == [p, q], (n, m, tilted, factors)
                replay(n, m, p, q, data)
                if n == 15_998_179_931 and m == 7 and tilted:
                    assert data[:3] == (29, 1176, 85)
                    assert data[3][1] == data[3][6] == (7, 7, 1778700)
                    assert 7*(p+q) == 1778700 + 35*1176
                    assert (work['modular_products'], work['fallback_gcds'],
                            work['proper_rows'], work['proper_fallbacks'],
                            work['equal_traces'], work['exact_hits']) == (761, 170, 0, 0, 2, 4)
                    print('Equal-trace example', n, factors, dict(work))
                totals[side].update(work)
                lengths[side].append(data[2])
                counts.append(work['modular_products'])
            wins[(counts[0] > counts[1])-(counts[0] < counts[1])] += 1
        comparison = tuple(wins[i] for i in (1, 0, -1))
        actual = tuple(tuple(w[key] for w in totals)
                       for key in ('pairs', 'modular_products', 'fallback_gcds'))
        assert (*actual, comparison) == target
        print(m, 'tilt wins/ties/losses', comparison)
        for label, w, heights in zip(('unshifted', 'tilted'), totals, lengths):
            print(m, label, 'length', min(heights), max(heights), dict(w))


if __name__ == '__main__':
    main()
