"""One shared table, with a different period count at each failure level.

Everything used to select and bound a schedule is integer arithmetic. The
large-input calculation uses upper bounds from tilted_trace_sieve_counts.
Only the complete-period control actually materializes its table.
"""
from itertools import combinations_with_replacement
from math import comb, isqrt, log2, prod

from experiments.sieve_forecast import coefficients, primes_through
from experiments.tilted_trace_sieve_counts import forecast


def up(a, b):
    return (a+b-1)//b


def shells(primes):
    """Number of residues failing exactly j local image-union tests."""
    def counts(p):
        misses = (p - (-1)**(p//2))//4
        return p-misses, misses
    return coefficients(primes, set(primes), counts)


def costs(T, populations, tails, chunks):
    """tails[j] bounds rows with at least j degenerate coefficients."""
    assert T >= 1 and len(populations) == len(tails) == len(chunks)
    assert 1 <= chunks[0] and chunks[-1] <= T and min(tails) >= 0
    assert all(x <= y for x,y in zip(chunks,chunks[1:]))
    assert all(x >= y for x,y in zip(tails,tails[1:]))
    widths = [up(T,c) for c in chunks]
    babies = sum(a*w for a,w in zip(populations,widths))
    giants = tails[0]*chunks[0] + sum(t*(c-b) for t,b,c in zip(tails[1:],chunks,chunks[1:]))
    return babies, giants


def best_schedule(T, populations, tails):
    """Minimize the certified sum over all nondecreasing chunk counts.

    At fixed width c -> ceil(T/c), prefer the smallest c giving that width.
    Each such c is either <= floor(sqrt(T))+1 or ceil(T/k) for
    k <= floor(sqrt(T))+1. Include the possible middle square.
    A prefix minimum enforces monotonicity at each level.
    """
    assert T > 0 and populations and len(populations) == len(tails)
    root = range(1, min(T, isqrt(T)+1)+1)
    choices = sorted(set(root) | {up(T,k) for k in root})
    widths = [up(T,c) for c in choices]
    prior = [0]*len(choices)
    parents = []
    for a,top,lower in zip(populations,tails,tails[1:]+[0]):
        assert top >= lower
        new, path = [], []
        best = 0
        for i,(c,w) in enumerate(zip(choices,widths)):
            if prior[i] < prior[best]:
                best = i
            new.append(prior[best]+a*w+(top-lower)*c)
            path.append(best)
        parents.append(path)
        prior = new
    i = prior.index(min(prior))
    chunks = []
    for path in reversed(parents):
        chunks.append(choices[i])
        i = path[i]
    chunks.reverse()
    babies, giants = costs(T,populations,tails,chunks)
    assert babies+giants == min(prior)
    return dict(chunks=chunks, widths=[up(T,c) for c in chunks],
                babies=babies, giants=giants, records=babies+giants)


def budget(first=19, *, compress=True):
    """Count all signed positions and CRT shift padding for m=307#/6."""
    data = forecast(endpoint=307,first=first,compress=compress)
    m, M, H, phi = (data[key] for key in ('m','period','H','phi'))
    T = up(2*H+M-2,M)
    populations = shells(data['selected'])
    tails = [phi]+[data['tails'][j] for j in range(1,len(populations))]
    schedule = best_schedule(T,populations,tails)
    assert sum(populations) == M
    # Certify through a full rectangle so the local product test has no
    # out-of-budget cells. No sign folding is assumed.
    s, t = 2**205, 5*2**203
    limit = s*t
    ps = primes_through(307)[2:]
    assert prod(ps) == m and prod(p-1 for p in ps) == phi
    assert 2*H+M-2 <= T*M < limit and limit == 5*2**408
    assert len(ps) == 61 and limit < 2**411
    bases = primes_through(3181)
    attempts = len(bases)
    assert attempts == 450 and bases[-1]**87 < 2**1023
    assert comb(attempts,87) > 2**314
    probes = attempts*(4+2*len(ps)+limit.bit_length()-1)
    assert probes == 241200 and attempts*(s+t) < 2**215
    assert attempts*isqrt(limit) < 2**215
    # The combined order fallback runs at most once.
    fallback = up(2**1025, (2**314)**2)
    assert fallback == 2**397
    old_records = 1705*prod(p-1 for p in ps if p <= 293) + 11*2**402
    if first == 19:
        assert schedule['records'] < 2**(405 if compress else 406)
        assert schedule['records'] < old_records
    # The row setup predates compression. Its counts are kept separate.
    least = min(data['selected'])
    return dict(first=first,compress=compress,period=M,periods=T,order_limit=limit,
                signed_span=2*H-1,padded_span=T*M,preselection_positions=attempts*(s+t),
                stride_powers=attempts,strip_probes=probes,lcm_updates=attempts,
                trial_limit=isqrt(limit),trial_cutoffs=attempts*isqrt(limit),
                repeated_divisions=attempts*(limit.bit_length()-1),sum_checks=fallback,
                local_polynomial_degree=s,local_points=t,local_refinement=s,
                alternative_gcd_sweep=m-1,unit_lanes=phi,square_lanes=phi//(2**len(ps)),
                inverse_entries=sum(p-1 for p in ps),row_updates=4*phi//3,
                period_updates=least*M//(least-1),local_entries=sum(data['selected']),
                old_records=old_records,**schedule)


def crt_labels(primes, options):
    """Emit (CRT value, sum of local tags) with one update per digit change.

    Each option list consists of (residue, tag) pairs. For unit rows the
    tag is an inverse contribution modulo the whole product. For baby
    labels each tag is zero or one according to the local failure test.
    """
    M = prod(primes)
    digits = []
    for p in primes:
        e = (M//p)*pow(M//p,-1,p)
        digits.append([((x*e)%M,tag) for x,tag in options(p,e)])
    ix = [0]*len(digits)
    x = sum(d[0][0] for d in digits) % M
    tag = sum(d[0][1] for d in digits)
    while True:
        yield x,tag
        for i,d in enumerate(digits):
            a,b = d[ix[i]]
            ix[i] = (ix[i]+1)%len(d)
            c,f = d[ix[i]]
            x = (x+c-a)%M
            tag += f-b
            if ix[i]:
                break
        else:
            return


def unit_lanes(primes):
    m = prod(primes)
    def options(p,e):
        return [(x,e*pow(x,-1,p)%m) for x in range(1,p)]
    for j,u in crt_labels(primes,options):
        # One Newton step lifts an inverse modulo m to an inverse modulo m².
        inv = u%m
        yield j,inv*(2-j*inv)%(m*m)


def local_images(primes):
    images = {}
    for p in primes:
        squares = {x*x % p for x in range(p)}
        other = (set(range(p))-squares) | {0}
        keep = squares | {(1+x)%p for x in other}
        assert 4*len(keep) == 3*p+(-1)**(p//2)
        images[p] = squares,keep
    return images


def sparse_labels(images, widths):
    """Visit each period residue once, then emit only its stored prefix."""
    M = prod(images)
    def options(p,_):
        keep = images[p][1]
        return [(a,int(a not in keep)) for a in range(p)]
    for a,j in crt_labels(images,options):
        for k in range(widths[j]):
            yield a+M*k


def factor_control(n):
    """Small end-to-end search with ordinary powers and an exhaustive gcd check."""
    from collections import Counter
    from math import gcd
    from experiments.tilted_trace_band import exact, layout

    selected, cap = [5,7], 2**21
    M = m = prod(selected)
    work = Counter()
    # Use the established layout as a reference and compare every CRT lane.
    K,L,H,rows = layout(n,m,True,work,cap)
    lanes = dict(unit_lanes(selected))
    assert lanes.keys() == rows.keys() and all(j*v%(m*m)==1 for j,v in lanes.items())
    T = up(2*H+M-2,M)
    chunks = [1,2,T]
    widths = [up(T,c) for c in chunks]
    images = local_images(selected)
    v = pow(2,L,n)
    for h in range(1,T*M+1):
        assert gcd(pow(v,h,n)-1,n) == 1
        work['order_gcds'] += 1
    babies = {y:pow(v,y,n) for y in sparse_labels(images,widths)}
    data = list(dict.fromkeys(rows[j] for j in lanes))
    found, matches = set(), []
    for a,t,center in data:
        C = center-L*(H-1)
        D,rem = divmod(C*C-4*a*t*n,m*m)
        assert not rem
        shift = bad = 0
        for r in selected:
            if a%r == 0:
                bad += 1
                continue
            inv = pow(48*C,-1,r)
            move = (D*inv + int(inv not in images[r][0]))%r
            shift += move*(M//r)*pow(M//r,-1,r)
        shift %= M
        for block in range(chunks[bad]):
            offset = M*widths[bad]*block
            giant = pow(2,a+t*n-C+L*(shift-offset),n)
            work['giants'] += 1
            for y,key in babies.items():
                g = gcd(giant-key,n)
                work['pair_gcds'] += 1
                if g > 1:
                    matches.append((a,t,C,shift,block,y,g))
                if 1 < g < n:
                    found.add(g)
                elif g == n:
                    exact(n,a,t,C+L*(offset+y-shift),work,found)
    return dict(factors=sorted(found | {n//f for f in found}),K=K,L=L,H=H,periods=T,
                lanes=len(rows),records=len(data),babies=len(babies),giants=work['giants'],
                pair_gcds=work['pair_gcds'],order_gcds=work['order_gcds'],matches=matches)


def control():
    """Exhaust an actual image union and all admissible counts per position."""
    selected = [5,7,11,13]
    M, T = prod(selected), 29
    images = local_images(selected)
    failed = [sum(a%p not in images[p][1] for p in selected) for a in range(M)]
    populations = shells(selected)
    assert [failed.count(j) for j in range(5)] == populations
    chunks = [1,2,4,8,16]
    widths = [up(T,c) for c in chunks]
    table = set(sparse_labels(images,widths))
    assert table == {a+M*k for a in range(M) for k in range(widths[failed[a]])}
    tails = [17,9,4,2,1]
    assert len(table) == costs(T,populations,tails,chunks)[0]
    cases = 0
    for x in range(T*M):
        for d in range(failed[x%M],len(chunks)):
            i, y = divmod(x,M*widths[d])
            assert i < chunks[d] and y in table and y+i*M*widths[d] == x
            cases += 1
    # Verify the optimizer independently over every monotone schedule at T=8.
    best = best_schedule(8,populations,tails)
    exhaustive = min(sum(costs(8,populations,tails,c))
                     for c in combinations_with_replacement(range(1,9),5))
    assert best['records'] == exhaustive
    return dict(period=M,periods=T,positions=T*M,table_size=len(table),
                admissible_cases=cases,brute_force_best=exhaustive)


if __name__ == '__main__':
    print('complete-period control', control())
    toy = factor_control(2740546749803)
    assert toy['factors'] == [1468079,1866757]
    print('factor control',toy)
    for merge in (False,True):
        data = budget(compress=merge)
        print('merge',merge,'periods',data['periods'],'chunks',data['chunks'])
        print('fraction of previous folded record budget',data['records']/data['old_records'])
        for key in ('babies','giants','records','old_records','alternative_gcd_sweep','unit_lanes',
                    'square_lanes','inverse_entries','row_updates','period_updates','local_entries',
                    'signed_span','padded_span','order_limit',
                    'preselection_positions','stride_powers','strip_probes','lcm_updates',
                    'trial_cutoffs','repeated_divisions','local_polynomial_degree',
                    'local_points','local_refinement','sum_checks'):
            print(key,data[key],'log2',round(log2(data[key]),6))
