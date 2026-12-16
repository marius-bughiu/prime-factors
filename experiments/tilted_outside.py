"""An omitted prime gives one uniformly forbidden digit in every tilted row."""
from collections import Counter
from math import gcd, log2, prod
from pathlib import Path
import re

from experiments.tilted_direct_shift import control, missing_table, missing_value, shifted_rows
from experiments.tilted_hexagon import parameters
from experiments.tilted_orbits import _ordered
from experiments.tilted_phases import certificate as previous
from experiments.tilted_prefix import group_bounds
from experiments.tilted_swap import PRIMES
from experiments.tilted_trace_band import exact
from experiments.tilted_trace_schedule import best_schedule
from experiments.tilted_trace_sieve_counts import up


def reprice(H, period, cells, tails, outside=(17,)):
    """Each outside prime multiplies the period by r but the cells by r-1."""
    M = period*prod(outside)
    T = up(2*H+M-2, M)
    A = [x*prod(p-1 for p in outside) for x in cells]
    result = best_schedule(T,A,tails)
    groups,total = group_bounds(T,A,tails,result['chunks'])
    return groups,total,dict(periods=T, period=M, cells=A, tails=tails, **result)


def certificate(outside=(17,)):
    primes = _ordered(outside)
    m = prod(PRIMES)
    if gcd(prod(primes),24*m)!=1:
        raise ValueError('use primes outside the stride')
    _,_,old = previous()
    _,_,H = parameters(m,2**1024)
    result = reprice(H,old['period'],old['cells'],old['tails'],primes)
    assert result[2]['periods']*result[2]['period'] < 2**413
    return result


def square_comparison(r):
    """Retain every lift of every permitted digit in the enlarged period."""
    _ordered((r,))
    m = prod(PRIMES)
    if gcd(24*m,r)!=1:
        raise ValueError('use a prime outside the stride')
    _,_,old = previous()
    _,_,H = parameters(m,2**1024)
    return reprice(H,r*old['period'],[r*x for x in old['cells']],old['tails'],(r,))


def check_table(r):
    table = missing_table(r)
    for a in range(r):
        for b in range(r):
            w = missing_value(table,a,b)
            assert all((a*x+b*pow(x,-1,r))%r != w for x in range(1,r))
    return r*r*(r-1)


def replay(n, outside=(17,)):
    """Use one common block count in this bounded comparison.

    Fourteen is the public upper bound on the number of oriented rows
    for m = 5*7. The baby table accepts every internal score, so we
    measure the effect of only the extra digit and charge its padding.
    """
    P, primes, selected, base = 2**26,(7,5),(7,),2
    m, M = prod(primes),prod(selected)*prod(outside)
    _,L,H = parameters(m,P)
    D = 2*H-2
    T = up(D+M,M)
    count = prod(selected)*prod(r-1 for r in outside)
    chunks = best_schedule(T,[count],[14])['chunks'][0]
    width = up(T,chunks)
    work, found, hits = Counter(),set(),[]
    work.update(periods=T,chunks=chunks)
    v = pow(base,L,n)
    for h in range(1,T*M+1):
        if gcd(pow(v,h,n)-1,n)!=1:
            raise ValueError('small base did not pass the local order check')
        work['order_gcds'] += 1
    babies = {y:pow(v,y,n) for y in range(M*width) if all(y%r for r in outside)}
    assert len(babies)==count*width
    work['babies'] = len(babies)
    step = pow(v,-M*width,n)
    for a,t,_,sign,F,initial in shifted_rows(n,primes,P,selected,base,work,outside=outside):
        giant = initial
        for b in range(chunks):
            if b:
                giant = giant*step%n
                work['extra_products'] += 1
            work['giants'] += 1
            for y,key in babies.items():
                g = gcd(giant-key,n)
                work['pair_gcds'] += 1
                if g==1:
                    continue
                x = b*M*width+y
                trace = sign*(F+L*x)
                top = max(a*n+t*P*P,a*P*P+t*n)//P
                valid = top-L*(D+1)<trace<=top
                hits.append((a,t,sign,F,x,trace,g,valid))
                if g<n:
                    found.add(g)
                elif valid:
                    exact(n,a,t,trace,work,found)
    return sorted(found | {n//f for f in found}),work,hits


def verify():
    groups,total,report = certificate()
    prior = previous()[1]
    assert 10000*total < 9855*prior
    assert report['periods']==132270 and report['records'] <= total
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedOutside.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert groups == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    print('rounded log2',log2(total),'prior saving %',100*(1-total/prior))
    for part in ('babies','giants','records'):
        print(part,report[part],'log2',log2(report[part]))
    for primes in ((17,),(41,),(17,41)):
        print(primes,log2(certificate(primes)[1]))
    for q in (17,41):
        print(q*q,log2(square_comparison(q)[1]))
    print('checked digit inputs',check_table(17))
    n = 2675009059502771
    for primes in ((),(17,)):
        control(n,2**26,(7,5),(7,),outside=primes)
        factors,work,hits = replay(n,primes)
        assert factors==[50000017,53500163]
        print('toy',primes,factors,work,hits)


if __name__ == '__main__':
    verify()
