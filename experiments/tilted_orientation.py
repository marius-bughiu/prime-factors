"""An end-to-end search retaining one order, then merging and sieving.

The large computation prices the search using prime lists and small
polynomials only. The small control uses explicit pairwise gcds.
"""
from collections import Counter
from math import gcd, isqrt, log2, prod
from pathlib import Path
import re

from experiments.projected_collision_rows import bracketing_rows
from experiments.sieve_forecast import primes_through
from experiments.tilted_prefix import group_bounds
from experiments.tilted_orbits import orbit_costs, orbit_lanes
from experiments.tilted_trace_band import exact
from experiments.tilted_trace_schedule import best_schedule, local_images, shells, sparse_labels
from experiments.tilted_trace_sieve_counts import forecast, up
from experiments.tilted_unordered import parameters


def record_budget(prefixes=8, clip=True, *, hexagon=False):
    data = forecast(first=19, smooth=12, slices=28 if hexagon else 11, tight=True,
                    clip=clip, unordered=True, prefixes=prefixes, hexagon=hexagon)
    return schedule(data, hexagon=hexagon)


def schedule(data, *, hexagon):
    """Use one schedule after bounding all tails for a fixed search."""
    ps = primes_through(307)[2:]
    setup = orbit_costs(ps)
    M, H = data['period'], data['H']
    T = up(2*H+M-2, M)
    A = shells(data['selected'])
    tails = list(data['tails'].values())
    assert tails[0] == setup['outputs'] and sum(A) == M
    assert tails == sorted(tails, reverse=True)
    assert 2*H+M-2 <= T*M < 7*2**409
    assert T == (5083610 if hexagon else 6284644)
    chosen = best_schedule(T, A, tails)
    return dict(period=M, periods=T, setup=setup, cells=A, tails=tails, **chosen)


def public_rows(n, primes, P, work, *, hexagon=False, stretch=None):
    """Both the tilt and the CRT label use public values before any gcd hit."""
    m = prod(primes)
    if P <= 0 or not P*P <= 2*n < 2*P*P or gcd(n,12*m) != 1 or gcd(m,24) != 1:
        raise ValueError('check the public size and unit conditions first')
    if stretch is not None and not hexagon:
        raise ValueError('a public stretch needs hexagon directions')
    if hexagon:
        from experiments.tilted_hexagon import direction, extent, parameters as hex_parameters
        _, L, H = hex_parameters(m,P) if stretch is None else extent(m,P,n,stretch)
    else:
        K, L, H = parameters(m,P)
    inv12, inv24, invn = pow(12,-1,m), pow(24,-1,m*m), pow(n,-1,12*m)
    work['setup_inverses'] = 3
    cache, records = {}, {}
    for j,J,B in orbit_lanes(n,primes,work):
        key = j*j % m
        if key not in cache:
            s = (12*((key+1)*inv12 % m)-1)*invn % (12*m)
            if hexagon:
                a,t,steps = direction(m,s,stretch=1 if stretch is None else stretch)
                work['gauss_steps'] += steps
            else:
                (a,e), _, steps = bracketing_rows(40*s-39, 480*m, K)
                t, rem = divmod(e+39*a,40)
                assert not rem and 0 < a <= K and (K+1)*abs(e) <= 480*m
                work['cf_steps'] += steps
            assert (t*n-a*key)%m == 0 and (a+t*n)%12 == 0
            cache[key] = a,t,max(a*n+t*P*P, a*P*P+t*n)//P
        a,t,top = cache[key]
        b = a+t*n
        r = (b+24*((a*J+t*n*B-b)*inv24 % (m*m))) % L
        C = r + L*((top-r)//L - 2*(H-1))
        assert (C*j-a*j*j-t*n)%(m*m) == 0
        # The witnesses are retained only to check the orientation afterwards.
        records.setdefault((a,t,C),[]).append(j)
    work['directions'] = len(cache)
    work['records'] = len(records)
    return L,H,records


def control(n, P=2**22, primes=(11,7,5), selected=(11,7), *, hexagon=False, reflect=False, stretch=None):
    """Exercise all joins on a toy product. No preselected factor lane."""
    m, M = prod(primes), prod(selected)
    if len(selected) != 2 or len(set(selected)) != 2 or not set(selected).issubset(primes):
        raise ValueError('select two distinct primes dividing the modulus')
    work = Counter()
    L,H,rows = public_rows(n, primes, P, work, hexagon=hexagon, stretch=stretch)
    T = up(2*H+M-2,M)
    chunks = [1,min(2,T),T]
    widths = [up(T,c) for c in chunks]
    images = local_images(selected)
    v = pow(2,L,n)
    for h in range(1,T*M+1):
        if gcd(pow(v,h,n)-1,n) != 1:
            raise ValueError('toy starting value failed its order check')
        work['order_gcds'] += 1
    if reflect:
        from experiments.tilted_pivot import orient, pivot_labels
        labels = pivot_labels(images,widths)
    else:
        labels = sparse_labels(images,widths)
    babies = {y:pow(v,y,n) for y in labels}
    work['babies'] = len(babies)
    found, matches = set(), []
    for (a,t,C),lanes in rows.items():
        D, rem = divmod(C*C-4*a*t*n,m*m)
        assert not rem
        sign, h, pivot = (orient(a,C,2*H-2,images) if reflect else (1,0,None))
        if reflect:
            work['reflections'] += int(sign == -1)
            work['pivot_'+str(pivot)] += 1
        shift = bad = 0
        for r in selected:
            if a%r == 0:
                bad += 1
                continue
            inv = pow(sign*48*C,-1,r)
            assert r != pivot or inv in images[r][0]
            move = (D*inv-h + int(inv not in images[r][0]))%r
            shift += move*(M//r)*pow(M//r,-1,r)
        shift %= M
        for block in range(chunks[bad]):
            offset = M*widths[bad]*block
            giant = pow(2,sign*(a+t*n-C)+L*(h+shift-offset),n)
            work['giants'] += 1
            for y,key in babies.items():
                g = gcd(giant-key,n)
                work['pairs'] += 1
                if g == 1:
                    continue
                # The last block can have padding. Incidental factors
                # from those positions are valid but do not witness coverage.
                i = sign*(offset+y-shift-h)
                matches.append((a,t,C,lanes,bad,block,i,g))
                if g < n:
                    found.add(g)
                elif not reflect or 0 <= i <= 2*H-2:
                    exact(n,a,t,C+L*i,work,found)
    return sorted(found | {n//f for f in found}),work,matches


def certificate(*, hexagon=False):
    report = record_budget(hexagon=hexagon)
    blocks, total = group_bounds(report['periods'], report['cells'],
                                 report['tails'], report['chunks'])
    return blocks, total, report


def verify():
    from experiments.tilted_trace_schedule import budget

    blocks, total, report = certificate()
    old = budget()['old_records']
    assert report['records'] <= total < 2**404 and 10*total < old
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedOrientation.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert blocks == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    print(len(blocks), 'groups, previous / rounded budget', old/total)
    for part in ('babies', 'giants', 'records'):
        print(part, report[part], 'log2', log2(report[part]))
    print('rounded', total, 'log2', log2(total))
    print('output rows', report['setup']['outputs'], 'CRT edges', report['setup']['edges'])
    for clip, n in ((True,0),(True,1),(True,2),(True,4),(False,8)):
        print('clip',clip,'prefixes',n,'log2 records',log2(record_budget(n,clip)['records']))
    factors, work, matches = control(9346999600093)
    assert factors == [2930093,3190001]
    assert matches == [(83,61,390144756,[276],0,0,15,3190001)]
    print('replay',factors,work,matches)


if __name__ == '__main__':
    verify()
