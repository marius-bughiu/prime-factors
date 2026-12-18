"""One common mixed-precision period, restricted shifts and fractional block widths."""
from bisect import bisect_left
from collections import Counter
from itertools import product
from math import gcd,log2,prod

from experiments.tilted_hexagon import parameters
from experiments.tilted_lifted import images,profile
from experiments.tilted_phases import certificate as reference
from experiments.tilted_swap import PRIMES,SELECTED
from experiments.tilted_trace_sieve_counts import up

LIFTS=(19,23,29,31,37)
OUTSIDE=(17,)
PHASE=(293,281,277,269)
Q=prod(LIFTS)*prod(OUTSIDE)
K=prod(PHASE)
PLAN=[(3,1,2250866),(4,2,1124338),(5,14,160613),(6,96,23423),
      (7,577,3897),(8,3465,649),(9,19219,117),(10,112428,20),
      (11,749520,3),(56,2248559,1)]


def table_data(selected, lifts=LIFTS, outside=OUTSIDE, phase=PHASE):
    """Digit and prefix counts in ascending score order, independent of the tails."""
    assert set(lifts)<=set(selected) and set(phase)<=set(selected)-set(lifts)
    assert not set(outside).intersection(selected) and all(r%4==1 for r in phase)
    M,q,k=prod(selected),prod(lifts)*prod(outside),prod(phase)
    assert gcd(k,M*q//k)==1
    # r=1 mod 4 uses +1. The unique singular center 0 still removes r-1 lifts.
    cumulative=profile(selected,tuple(lifts)+tuple(outside),{r for r in lifts if r%4==3})
    assert cumulative[-1]==M*prod(lifts)*prod(r-1 for r in outside)
    cells=[x-y for x,y in zip(cumulative,[0]+cumulative)]
    drop=[1]
    for size in sorted(r*r if r in lifts else r for r in selected):
        drop.append(drop[-1]*size)
    return dict(period=M,q=q,k=k,cells=cells,drop=drop,prefixes=cumulative[-1]//k)


def width(M,D,q,B,c):
    """Block capacity includes the initial shift and rounding the row step down."""
    return up(D*B+M*q*(1 if c==1 else c+1),M*c*B)


def baby_price(selected,plan,*,data=None):
    if data is None:
        data=table_data(selected)
    start=numerator=0
    for j,c,w in plan:
        assert j>=start
        numerator+=w*sum(data['cells'][start:j+1])
        start=j+1
    assert start==len(selected)+1
    return up(numerator,data['q'])+data['prefixes']


def price(selected,D,plan,tails,*,data=None,unit=2**360,limit=2**413):
    """An ordinary fixed c_j schedule. A variable giant estimate can use baby_price alone."""
    if data is None:
        data=table_data(selected)
    M,q=data['period'],data['q']
    previous=giants=start=0
    prev_w=limit+1
    for j,c,w in plan:
        assert start<=j and previous<c and w<prev_w
        assert width(M,D,q,data['drop'][j],c)<=w and w*M*c<limit
        giants+=(c-previous)*up(tails[start],unit)*unit
        previous,start,prev_w=c,j+1,w
    babies=baby_price(selected,plan,data=data)
    return babies+giants,dict(babies=babies,giants=giants,**data)


def certificate():
    D=2*parameters(prod(PRIMES),2**1024)[2]-2
    return price(SELECTED,D,PLAN,reference()[2]['tails'])


def widths(plan):
    return [w for i,(last,c,w) in enumerate(plan)
            for _ in range((plan[i-1][0]+1 if i else 0),last+1)]


def pattern(selected,lifts,phase,outside):
    """Bounded control. List the prefixes and the exact-score suffix alphabets."""
    core=sorted(set(selected)-set(phase),reverse=True)
    mods=[r*r if r in lifts else r for r in core]
    R=prod(mods)*prod(outside)
    K=prod(phase)
    local={r:images(r,r in lifts,r in lifts and r%4==3) for r in selected}
    alphabet=[[] for _ in range(len(phase)+1)]
    for x in range(K):
        t=sum(x%r not in local[r][1] for r in phase)
        alphabet[t].append(x)
    inverse=pow(R,-1,K)
    steps=[sorted(x*inverse%K for x in group) for group in alphabet]
    def prefixes():
        allmods=mods+list(outside)
        basis=[R//m*pow(R//m,-1,m) for m in allmods]
        digits=[range(m) for m in mods]+[range(1,r) for r in outside]
        for word in product(*digits):
            u=sum(z*b for z,b in zip(word,basis))%R
            s,seek=0,True
            for r,x in zip(core,word):
                sq,ok=local[r]
                if seek and r%4==3:
                    seek=x not in sq
                    s+=int(seek)
                else:
                    s+=int(x not in ok)
            yield u,s
    return R,K,prefixes,steps


def histogram(M,ws,R,K,prefixes,steps):
    """Find a common translation by counting start, length and suffix score."""
    inv=pow(R,-1,K)
    hist=Counter()
    for u,s in prefixes():
        for t,allowed in enumerate(steps):
            count=up(M*ws[s+t]-u,R)
            if count and allowed:
                hist[u*inv%K,count,t]+=1
    def cyclic(allowed,start,n):
        full,tail=divmod(n,K)
        stop=start+tail
        extra=bisect_left(allowed,stop)-bisect_left(allowed,start)
        if stop>K:
            extra+=bisect_left(allowed,stop-K)
        return len(allowed)*full+extra
    return [sum(copies*cyclic(steps[t],(x-theta*inv)%K,n)
                for (x,n,t),copies in hist.items()) for theta in range(K)]


def generate(M,ws,R,K,prefixes,steps,theta):
    """Emit the required labels by cyclic successor, without scanning any empty gap."""
    inv=pow(R,-1,K)
    for u,s in prefixes():
        start=(u-theta)*inv%K
        for t,allowed in enumerate(steps):
            if not allowed:continue
            end=up(M*ws[s+t]-u,R)
            j=bisect_left(allowed,start)
            delta=-start
            while True:
                if j==len(allowed):
                    j=0
                    delta+=K
                i=allowed[j]+delta
                if i>=end:
                    break
                yield u+R*i
                j+=1


def row_shape(a,selected,lifts,last):
    """Free all failures, then enough extra coordinates to fill the group budget."""
    free={r for r in selected if a%r==0}
    assert len(free)<=last
    # Prefer large free digits. The pivot is chosen among those still constrained.
    extra=sorted(set(selected)-free,key=lambda r:r*r if r in lifts else r,reverse=True)
    free.update(extra[:last-len(free)])
    active=sorted(set(selected)-free,reverse=True)
    pivot=next((r for r in active if r%4==3),None)
    return active,pivot


def shifted(n,a,t,C,D,m,active,pivot,lifts,phase,theta,missing):
    """Small control, solving the congruences again from each original row."""
    sign=1
    if pivot is not None and pow(48*C,(pivot-1)//2,pivot)!=1:
        sign=-1
    h=D if sign<0 else 0
    delta,rem=divmod(C*C-4*a*t*n,m*m)
    assert not rem
    L=24*m*m
    congruences=[]
    for r in active:
        size=r*r if r in lifts else r
        g=pow(sign*48*C,-1,size)
        eta=0
        if pow(g,(r-1)//2,r)!=1:
            eta=-1 if r in lifts and r%4==3 else 1
        congruences.append((size,delta*g-h+eta+(theta if r in phase else 0)))
    from experiments.tilted_direct_shift import missing_value
    for r,table in missing.items():
        w=missing_value(table,a,t*n)
        congruences.append((r,sign*(C-w)*pow(L,-1,r)-h))
    period=prod(r for r,_ in congruences)
    Z=sum(period//r*pow(period//r,-1,r)*z for r,z in congruences)%period
    return sign,sign*C-L*(h+Z),period


def replay(n):
    """A full bounded product-only run, with direct gcd comparisons."""
    from experiments.tilted_direct_shift import missing_table
    from experiments.tilted_orientation import public_rows
    from experiments.tilted_trace_band import exact
    P,selected,lifts,outside,phase=2**26,(11,7,5),(7,),(17,),(5,)
    M=m=prod(selected)
    if n%17==0:
        raise ValueError('first split the outside divisor')
    work,found,hits=Counter(),set(),[]
    L,H,rows=public_rows(n,selected,P,work,hexagon=True)
    D=2*H-2
    data=table_data(selected,lifts,outside,phase)
    plan=[(j,c,width(M,D,data['q'],data['drop'][j],c)) for j,c in ((1,1),(2,2),(3,4))]
    ws=widths(plan)
    R,k,prefixes,steps=pattern(selected,lifts,phase,outside)
    prices=histogram(M,ws,R,k,prefixes,steps)
    theta=min(range(k),key=prices.__getitem__)
    work['phase']=theta
    work['prefixes']=data['prefixes']
    work['budget']=baby_price(selected,plan,data=data)
    assert sum(prices)<=k*work['budget']
    v=pow(2,L,n)
    for i in range(1,max(M*c*w for _,c,w in plan)+1):
        if gcd(pow(v,i,n)-1,n)!=1:
            raise ValueError('small base did not pass the local order check')
        work['order_gcds']+=1
    babies={y:pow(v,y,n) for y in generate(M,ws,R,k,prefixes,steps,theta)}
    work['babies']=len(babies)
    assert prices[theta]==len(babies)
    missing={r:missing_table(r) for r in outside}
    for a,t,C in rows:
        d=sum(a%r==0 for r in selected)
        last,c,w=next(row for row in plan if row[0]>=d)
        active,pivot=row_shape(a,selected,lifts,last)
        sign,F,period=shifted(n,a,t,C,D,m,active,pivot,lifts,phase,theta,missing)
        step=(M*w//period)*period if c>1 else M*w
        assert period*data['drop'][last]<=M*data['q'] and D+period<=c*step
        work['rows']+=1
        work['free_extras']+=last-d
        giant=pow(2,sign*(a+t*n)-F,n)
        jump=pow(v,-step,n)
        for b in range(c):
            if b:
                giant=giant*jump%n
            work['giants']+=1
            for y,key in babies.items():
                g=gcd(giant-key,n)
                work['pair_gcds']+=1
                if g==1:
                    continue
                x=b*step+y
                trace=sign*(F+L*x)
                valid=C<=trace<=C+L*D
                hits.append((a,t,d,sign,F,period,b,y,x,trace,g,valid))
                if g<n:
                    found.add(g)
                elif valid:
                    exact(n,a,t,trace,work,found)
    return sorted(found | {n//f for f in found}),work,hits


def verify():
    import json
    from pathlib import Path
    import re
    from experiments.tilted_lifted import certificate as previous
    total,data=certificate()
    prior=previous()[0]
    assert 10000*total<9609*prior and data['prefixes']<2**388
    root=Path(__file__).resolve().parents[1]
    source=(root/'PrimeFactors'/'TiltedFractional.lean').read_text()
    block=source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows=re.findall(r'\((\d+), (\d+), (\d+)\)',block)
    assert PLAN==[tuple(map(int,row)) for row in rows] and f'total = {total}' in source
    for part in ('babies','giants','prefixes'):
        print(part,data[part],'log2',log2(data[part]))
    print('rounded',total,'log2',log2(total),'prior saving %',100*(1-total/prior))
    case,=json.loads((root/'benchmarks'/'tilted-fractional.json').read_text())
    factors,work,hits=replay(int(case['n']))
    assert list(map(str,factors))==case['factors']
    for k in ('phase','prefixes','budget','rows','free_extras','order_gcds','babies',
              'giants','pair_gcds','quadratics'):
        assert work[k]==case[k]
    print('small replay',factors,work,hits)


if __name__=='__main__':
    verify()
