"""Visit a single orientation of each unit pair, with a lifted inverse.

The orientation rule follows experiments.midpoint_weights.residue_pairs.
Use the largest prime first while tied. Once the first strict comparison
fixes the orientation, reorder the unrestricted loops to reduce carries.
No dependence on a trace width, weight choice, or order test.
"""
from collections import Counter
from itertools import islice
from math import gcd, isqrt, log2, prod

from experiments.sieve_forecast import primes_through


def _ordered(primes):
    ps = sorted(primes, reverse=True)
    if (not ps or len(set(ps)) != len(ps)
            or any(r < 3 or r % 2 == 0 or any(r % d == 0 for d in range(3, isqrt(r)+1, 2))
                   for r in ps)):
        raise ValueError("use distinct odd primes")
    return ps


def orbit_costs(primes, n=None):
    """Exact counts for a unit n, otherwise upper bounds over all units.

    Each edge is one chosen digit and two accumulator additions. The empty
    suffix has no edges and one completion. Costs include the tied prefixes.
    """
    ps = _ordered(primes)
    m = prod(ps)
    if n is not None and gcd(n, m) != 1:
        raise ValueError("the product must be a unit")
    units = fixed = 1
    free = tied = 0
    for r in reversed(ps):
        choices = (0, 2) if n is None else (2 if pow(n, (r-1)//2, r) == 1 else 0,)
        tied = max(f*(1+tied) + ((r-1-f)//2)*(1+free) for f in choices)
        fixed *= max(choices)
        units *= r-1
        free += units
    return dict(m=m, units=units, fixed=fixed, outputs=(units+fixed)//2, edges=tied,
                additions=2*tied, leaf_reductions=3*((units+fixed)//2),
                digit_inverses=sum(r-1 for r in ps), crt_inverses=len(ps))


def orbit_lanes(n, primes, work):
    """Yield (j,J,B) with J = j mod m and JB = 1 mod m². Pass a Counter."""
    ps = _ordered(primes)
    m = prod(ps)
    if gcd(n, m) != 1:
        raise ValueError("the product must be a unit")
    square = m*m
    stages = []
    for r in ps:
        mod = r*r
        scale = square//mod
        scale *= pow(scale, -1, mod)
        work['crt_inverses'] += 1
        digits, kept = [], []
        nr = n % r
        for x in range(1, r):
            inv = pow(x, -1, mod)
            work['digit_inverses'] += 1
            y = nr*inv % r
            row = (scale*x % square, scale*inv % square, x == y)
            digits.append(row)
            if x <= y:
                kept.append(row)
        stages.append((digits, kept))

    def leaf(j, b, fixed):
        work['fixed'] += int(fixed)
        work['outputs'] += 1
        work['leaf_reductions'] += 3
        return j % m, j % square, b % square

    def free(i, stop, j, b):
        if i < stop:
            yield leaf(j, b, False)
            return
        for x, inv, _ in stages[i][0]:
            work['edges'] += 1
            work['additions'] += 2
            yield from free(i-1, stop, j+x, b+inv)

    def tied(i, j, b):
        if i == len(stages):
            yield leaf(j, b, True)
            return
        for x, inv, equal in stages[i][1]:
            work['edges'] += 1
            work['additions'] += 2
            if equal:
                yield from tied(i+1, j+x, b+inv)
            else:
                yield from free(len(stages)-1, i+1, j+x, b+inv)

    yield from tied(0, 0, 0)


def control(n, primes):
    """Only the tiny reference comparison scans the complete unit group."""
    ps = _ordered(primes)
    counts = orbit_costs(ps, n)
    m = counts['m']
    if m > 10000:
        raise ValueError("control limited to small products of primes")
    def key(x):
        return tuple(x % r for r in ps)
    expected = {j for j in range(1,m) if gcd(j,m) == 1
                and key(j) <= key(n*pow(j,-1,m) % m)}
    work = Counter()
    seen = set()
    for j,J,B in orbit_lanes(n, ps, work):
        assert j not in seen and J % m == j and J*B % (m*m) == 1
        seen.add(j)
        # One signed stationary coefficient pair per output. The reference
        # inverse of the canonical residue is computed in this check only.
        a = 1 - (j % 7)
        t = a*j*j*pow(n,-1,m) % m
        assert (a*(J-j) + t*n*(B-pow(j,-1,m*m))) % (m*m) == 0
    assert seen == expected
    assert all(work[k] == counts[k] for k in (
        'outputs','fixed','edges','additions','leaf_reductions','digit_inverses','crt_inverses'))
    return work


def factor_control(n):
    """Toy recovery from a product alone. Use a simple interval in both orders."""
    from experiments.projected_collision_rows import bracketing_rows
    from experiments.tilted_trace_band import exact

    ps, P = [11,7,5], 2048
    m = prod(ps)
    if not (P*P//2 <= n < P*P) or gcd(n, 6*m) != 1:
        raise ValueError("use a 22-bit product coprime to 6m")
    low, K, L = (n+P-1)//P, isqrt(72*m), 24*m*m
    inv12 = pow(12,-1,m)
    invn = pow(n,-1,12*m)
    inv24 = pow(24,-1,m*m)
    work, cache, found, traces = Counter(), {}, set(), []
    work['setup_inverses'] = 3
    for j,J,B in orbit_lanes(n, ps, work):
        sq = j*j % m
        if sq not in cache:
            s = (12*((sq+1)*inv12 % m)-1)*invn % (12*m)
            (a,err), _, steps = bracketing_rows(s-1,12*m,K)
            t = a+err
            assert 0 < a <= K and (t*n-a*sq) % m == 0 and (a+t*n) % 12 == 0
            cache[sq] = a,t
            work['cf_steps'] += steps
            work['directions'] += 1
        a,t = cache[sq]
        b = a+t*n
        residue = (a*J+t*n*B) % (m*m)
        c = (b+24*((residue-b)*inv24 % (m*m))) % L
        lo = a*low+min(t*low,t*P)
        hi = a*P+max(t*low,t*P)
        for z in range(c-L*((c-lo)//L),hi+1,L):
            traces.append((j,a,t,z))
            exact(n,a,t,z,work,found)
    return dict(factors=sorted(found | {n//f for f in found}), traces=traces,
                K=K, L=L, **work)


def full_size():
    """Analytic counts plus a capped, all-fixed-possible setup stress test."""
    ps = primes_through(307)[2:]
    counts = orbit_costs(ps)
    assert counts['fixed'] == 2**61 and counts['outputs'] < 2**403
    assert 500*counts['edges'] < 251*counts['units']  # < 1.004 per emitted lane
    work = Counter()
    rows = list(islice(orbit_lanes(1, ps, work), 128))
    m = counts['m']
    assert len({j for j,_,_ in rows}) == 128
    assert all(J % m == j and J*B % (m*m) == 1 for j,J,B in rows)
    assert work['digit_inverses'] == 8516 and work['crt_inverses'] == 61
    return counts, work


if __name__ == '__main__':
    for n in (137*251, 1013*1783, 1):
        print('control', n, dict(control(n, [5,7,11])))
    import json
    from pathlib import Path
    fixture = Path(__file__).resolve().parents[1] / 'benchmarks' / 'tilted-orbits.json'
    for case in json.loads(fixture.read_text()):
        result = factor_control(int(case['n']))
        assert list(map(str,result['factors'])) == case['factors']
        for field in ('outputs','edges','directions','cf_steps','quadratics','exact_hits'):
            assert result[field] == case[field]
        print('factor control', result)
    costs, sample = full_size()
    print('log2 upper bounds', {k: log2(costs[k]) for k in ('outputs','edges','additions')})
    print('first 128, N=1', dict(sample))
