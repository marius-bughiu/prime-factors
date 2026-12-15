"""Charge ten companion directions only on unusually degenerate rows."""
from collections import Counter
from math import gcd, isqrt, log2

from experiments.tilted_trace_band import exact, layout
from experiments.tilted_trace_schedule import best_schedule, shells, up
from experiments.tilted_trace_sieve_counts import forecast


def half_width(K, E, P, D, L):
    W = (K*D+E)**2//(4*K*P*L)
    return (W+1)//2+1


def budget(*, clip=False):
    data = forecast(smooth=12, tight=True, clip=clip)
    raw = forecast(smooth=12, tight=True, compress=False, clip=clip)
    m, K, R = (data[key] for key in ('m', 'K', 'period'))
    P, L = 2**1024, 24*m*m
    D = P-707*P//1000

    def periods(x, y):
        cap = x*K//y
        error = x*12*m*P//(y*(K+1))
        H = half_width(cap, error, P, D, L)
        return up(2*H+R-2, R)

    T, short, long = periods(1,1), periods(1,5), periods(7,1)
    G = list(data['tails'].values())
    F = list(raw['tails'].values())
    base = best_schedule(T, shells(data['selected']), G)
    c, w = base['chunks'], base['widths']
    assert len(data['selected']) == 56 and min(data['selected']) >= 10
    assert T == 2410320 and short <= up(T,5)+1 and long <= 7*w[4]
    # The compressed ordinary rows include all short exceptional rows.
    # A running maximum provides a monotone upper cost for tail summation.
    a = [n if i < 10 else max(c[9], up(short,w[i])) for i,n in enumerate(c)]
    assert all(x <= y for x,y in zip(a,a[1:]))
    normal = G[0]*a[0]+sum(g*(x-y) for g,x,y in zip(G[1:],a[1:],a))
    # No merging is credited for any replacement. Charge raw lanes.
    extra = up(long,w[4])*F[10]
    total = base['babies']+normal+extra
    assert total < base['records'] < 2**404
    return dict(periods=(T,short,long), original=base['records'],
                babies=base['babies'], retained=normal, extra=extra,
                replacement_limit=F[10], records=total)


def candidates(n, m, P, S, j, a, t, K, selected):
    M = 12*m
    s = (12*((j*j+1)*pow(12,-1,m)%m)-1)*pow(n,-1,M)%M
    z, rem = divmod(t-s*a,M)
    assert not rem and gcd(a,z) == 1
    y = pow(z,-1,a)
    x = (1-y*z)//a
    b, u = -y, M*x-s*y
    assert a*u-t*b == M
    e, f = P*t-S*a, P*u-S*b
    assert 5*a >= K or 5*abs(e)*(K+1) >= P*M
    k = -(b//a if a*P*M >= K*abs(e)*(K+1) else f//e)-5
    for i in range(10):
        A, B = b+(k+i)*a, u+(k+i)*t
        if A < 0:
            A, B = -A, -B
        assert 0 < A <= 7*K and abs(P*B-S*A)*(K+1) <= 7*P*M
        assert (B-s*A)%M == 0
        yield sum(A%r == 0 for r in selected), A, B


def control(n=2119867):
    """Use a smaller trigger of one for two local primes. Search every lane."""
    m, P, selected = 19*23, 2048, [19,23]
    S = isqrt(n)
    work, found, switched = Counter(), set(), {}
    K, L, _, rows = layout(n,m,True,work,P)
    for j,(a,t,_) in rows.items():
        fails = sum(a%r == 0 for r in selected)
        x, y = 1, 1
        work['local_tests'] += len(selected)
        if fails:
            if 5*a <= K and 5*abs(P*t-S*a)*(K+1) <= 12*m*P:
                y = 5
                work['short'] += 1
            else:
                many = list(candidates(n,m,P,S,j,a,t,K,selected))
                work['companions'] += 1
                work['alternatives'] += len(many)
                work['local_tests'] += len(many)*len(selected)
                assert sum(h for h,_,_ in many) <= len(selected)-fails
                h, a, t = min(many)
                assert h == 0
                x = 7
                switched[j] = a,t
                work['replaced'] += 1
        H = half_width(x*K//y, x*12*m*P//(y*(K+1)), P, P-S, L)
        e = P*t-S*a
        top = (a*(P*S+n)+max(e*S,e*P))//P
        b = a+t*n
        residue = (a*j+t*n*pow(j,-1,m*m))%(m*m)
        r = (b+24*((residue-b)*pow(24,-1,m*m)%(m*m)))%L
        C = r+L*((top-r)//L-(H-1))

        def trace(v):
            return (pow(2,v,n)+pow(2,-v,n))%n
        giant = trace(b-C)
        for i in range(H):
            d = gcd(giant-trace(L*i),n)
            work['pair_gcds'] += 1
            if 1 < d < n:
                found.add(d)
            elif d == n:
                exact(n,a,t,C+L*i,work,found)
                if i:
                    exact(n,a,t,C-L*i,work,found)
        if j in switched:
            switched[j] = a,t,C,H
    return sorted(found),work,switched


def verify():
    costs = budget()
    print(costs)
    print('log2 records', log2(costs['records']), 'saved %',
          100*(costs['original']-costs['records'])/costs['original'])
    factors,work,switched = control()
    assert factors == [1051,2017]
    assert (work['rows'],work['replaced'],work['pair_gcds']) == (396,56,396)
    p,q = factors
    j, L = p%(19*23), 24*(19*23)**2
    a,t,C,H = switched[j]
    i, rem = divmod(a*p+t*q-C,L)
    assert not rem and abs(i) < H
    print('control', factors, work, 'true lane', j, switched[j], 'index', i)


if __name__ == '__main__':
    verify()
