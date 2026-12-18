"""Pay for extra square digits only on the long shared table bands."""
from collections import Counter
from math import gcd, log2, prod
from pathlib import Path
import re

from experiments.tilted_direct_shift import shifted_rows
from experiments.tilted_hexagon import extent, parameters, row_span
from experiments.tilted_outside import certificate as outside_price
from experiments.tilted_phases import certificate as previous
from experiments.tilted_swap import PRIMES, SELECTED
from experiments.tilted_trace_band import exact

# Last failure count, period multiplier, chunk count, width in units of M.
PLAN = [(3, 7429, 1, 2258416), (4, 7429, 2, 1129208), (5, 7429, 16, 141151),
        (6, 323, 100, 22610), (7, 323, 581, 3876), (8, 19, 3481, 646),
        (9, 19, 19725, 114), (10, 1, 118346, 19), (11, 1, 749520, 3),
        (56, 1, 2248560, 1)]


def images(r, fine, negative):
    """The two zero centers have only one lift apiece."""
    sq = {x*x%r for x in range(r)}
    n = r*r if fine else r
    square = {0} | {x for x in range(n) if x%r and x%r in sq}
    other = {0} | {x for x in range(n) if x%r not in sq}
    eta = -1 if negative else 1
    ordinary = square | {(x+eta)%n for x in other}
    return square,ordinary


def profile(selected, extra, negative):
    """Count all tuples by the adaptive score, then apply active outside digits."""
    adaptive = ordinary = [1]
    for r in sorted(selected):
        n = r*r if r in extra else r
        square,keep = images(r,r in extra,r in negative)
        def step(good,yes,no):
            return [good*x+(n-good)*y for x,y in zip(yes+[0],[0]+no)]
        if r%4==3:
            adaptive = step(len(square),ordinary,adaptive)
        else:
            adaptive = step(len(keep),adaptive,adaptive)
        ordinary = step(len(keep),ordinary,ordinary)
    assert sum(adaptive)==prod(selected)*prod(r for r in extra if r in selected)
    outside = prod(r-1 for r in extra if r not in selected)
    return [outside*sum(adaptive[:i+1]) for i in range(len(adaptive))]


def bands(selected, extra, plan, D):
    """Check all divisibilities and charge a complete leading partial period."""
    M = prod(selected)
    negative = set(extra).intersection(selected)
    assert all(r%4==3 for r in negative)
    prior_q,prior_c = prod(extra),0
    levels = []
    for i,(last,q,c,w) in enumerate(plan):
        z = plan[i+1][-1] if i+1<len(plan) else 0
        assert prior_q%q==w%q==0 and prior_c<=c and w>z
        assert D+M*q <= M*w*c and last>=len(levels)
        digits = tuple(r for r in extra if q%r==0)
        assert prod(digits)==q
        levels.extend([digits]*(last+1-len(levels)))
        A = profile(selected,digits,negative)[last]
        yield last,digits,c,w,z,A,A*(w//q-z//q)
        prior_q,prior_c = q,c
    assert len(levels)==len(selected)+1


def certificate():
    prior,price,report = previous()
    D = 2*parameters(prod(PRIMES),2**1024)[2]-2
    M = prod(SELECTED)
    assert M==report['period']
    babies = giants = words = previous_c = 0
    rows = list(bands(SELECTED,(17,19,23),PLAN,D))
    assert len(rows)==len(prior)
    for (j,digits,c,w,z,A,B),(last,_,G,_) in zip(rows,prior):
        assert j==last and M*w*c < 2**413
        babies += B
        giants += (c-previous_c)*G*2**360
        words += A
        previous_c = c
    total = babies+giants
    assert words < 2**397 and 10000*total < 9565*price
    return total,dict(babies=babies,giants=giants,words=words,previous=price)


def accepted(selected, digits, negative, maximum, n, v, inverse, work):
    """Direct CRT walk. Every visited prefix has at least one valid extension."""
    period = prod(selected)*prod(digits)
    levels = []
    outside = set(digits).difference(selected)
    for r in sorted(set(selected)|outside,reverse=True):
        fine = r in digits and r in selected
        size = r*r if fine else r
        e = (period//size)*pow(period//size,-1,size)
        work['baby_inverses'] += 1
        table = []
        sq,keep = images(r,fine,r in negative)
        for x in range(int(r in outside),size):
            add = x*e%period
            table.append((add,pow(v,add,n),pow(inverse,period-add,n),x))
            work['baby_setup_powers'] += 2
        # The two booleans indicate seeking and permission to add a miss.
        choices = {}
        for seek in (False,True):
            pivot = seek and r%4==3 and r not in outside
            for slack in (False,True):
                options = []
                for add,step,wrap,x in table:
                    miss = int(r not in outside and x not in (sq if pivot else keep))
                    if not miss or slack:
                        options.append((add,step,wrap,miss,seek and not (pivot and not miss)))
                choices[seek,slack] = options
        levels.append(choices)

    def visit(i,residue,key,remaining,seek):
        if i==len(levels):
            work['words'] += 1
            yield residue,key
            return
        for add,step,wrap,miss,state in levels[i][seek,remaining>0]:
            nxt = residue+add
            multiplier = wrap if nxt>=period else step
            work['baby_edges'] += 1
            yield from visit(i+1,nxt%period,key*multiplier%n,remaining-miss,state)

    yield from visit(0,0,1,maximum,True)


def table(n,v,selected,extra,rows,work):
    """Generate only admissible words, in disjoint bands. No dense period scan."""
    M = prod(selected)
    negative = set(extra).intersection(selected)
    inverse = pow(v,-1,n)
    work['baby_inverses'] += 1
    for last,digits,_,w,z,A,B in rows:
        period = M*prod(digits)
        start = M*z//period*period
        first = pow(v,start,n)
        jump = pow(v,period,n)
        work['baby_setup_powers'] += 2
        before = work['words']
        for residue,key in accepted(selected,digits,negative,last,n,v,inverse,work):
            y = start+residue
            key = first*key%n
            work['baby_products'] += 1
            while y<M*w:
                if y>=M*z:
                    work['babies'] += 1
                    yield y,key
                else:
                    work['skipped_leading'] += 1
                y += period
                if y<M*w:
                    key = key*jump%n
                    work['baby_products'] += 1
        assert work['words']-before==A and B==A*((M*w-start)//period)


def replay(n):
    """A bounded mixed-period run. All factors are unknown at entry."""
    P, primes, selected, extra, base = 2**26,(11,7),(11,7),(7,17),2
    plan = [(0,119,1,238),(1,7,3,21),(2,1,9,6)]
    return run(n,P,primes,selected,extra,base,plan)


def run(n,P,primes,selected,extra,base,plan,*,bins=1,stretch=None):
    """Compare schedules with the same join, including all padding and order checks."""
    M, m = prod(selected), prod(primes)
    R,L,H = parameters(m,P) if stretch is None else extent(m,P,n,stretch)
    D = 2*H-2
    rows = list(bands(selected,extra,plan,D))
    levels,counts,widths = [],[],[]
    for last,digits,c,w,*_ in rows:
        repeat = last+1-len(levels)
        levels.extend([digits]*repeat)
        counts.extend([c]*repeat)
        widths.extend([w*M]*repeat)
    work, found, hits = Counter(),set(),[]
    v = pow(base,L,n)
    for h in range(1,max(c*w for c,w in zip(counts,widths))+1):
        if gcd(pow(v,h,n)-1,n)!=1:
            raise ValueError('small base did not pass the local order check')
        work['order_gcds'] += 1
    babies = dict(table(n,v,selected,extra,rows,work))
    assert len(babies)==work['babies'] and all(key==pow(v,y,n) for y,key in babies.items())
    assert len(babies)+work['skipped_leading']==sum(row[-1] for row in rows)
    steps = [pow(v,-width,n) for width in widths]
    work['chunk_setup_powers'] += len(steps)
    for a,t,d,sign,F,initial in shifted_rows(n,primes,P,selected,base,work,levels=levels,
                                             stretch=stretch,bins=bins):
        work['rows_'+str(d)] += 1
        span,count = D,counts[d]
        if bins != 1:
            _,span = row_span(a,t,R,H,stretch or 1,bins)
            count = (span+M*prod(levels[d])-1)//widths[d]+1
            assert 0 < count <= counts[d]
            work['row_counts'] += 1
        giant = initial
        for b in range(count):
            if b:
                giant = giant*steps[d]%n
                work['extra_products'] += 1
            work['giants'] += 1
            for y,key in babies.items():
                g = gcd(giant-key,n)
                work['pair_gcds'] += 1
                if g==1:
                    continue
                x = b*widths[d]+y
                trace = sign*(F+L*x)
                top = max(a*n+t*P*P,a*P*P+t*n)//P
                valid = top-L*(span+1)<trace<=top
                hits.append((a,t,d,sign,F,x,trace,g,valid))
                if g<n:
                    found.add(g)
                elif valid:
                    exact(n,a,t,trace,work,found)
    assert work['power_products']==work['outputs']-work['walks']
    return sorted(found | {n//f for f in found}),work,hits


def verify():
    import json
    total,report = certificate()
    prior = outside_price()[1]
    assert 10000*total < 9706*prior
    root = Path(__file__).resolve().parents[1]
    source = (root / 'PrimeFactors' / 'TiltedLifted.lean').read_text()
    block = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)',block)
    assert PLAN == [tuple(map(int,row)) for row in rows] and f'total = {total}' in source
    for part in ('babies','giants','words'):
        print(part,report[part],'log2',log2(report[part]))
    print('rounded', total, 'log2',log2(total),'prior saving %',100*(1-total/prior))
    case, = json.loads((root / 'benchmarks' / 'tilted-lifted.json').read_text())
    factors,work,hits = replay(int(case['n']))
    assert list(map(str,factors))==case['factors']
    for k in ('outputs','walks','power_products','words','baby_edges','baby_products',
              'skipped_leading','babies','giants','order_gcds','pair_gcds'):
        assert work[k]==case[k]
    print('bounded replay',factors,work,hits)


if __name__ == '__main__':
    verify()
