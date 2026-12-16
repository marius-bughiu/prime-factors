"""Optimize the number of omitted active primes within each counting class.

The approximation to a logarithm is just a partition key. Every cost and
every comparison that certifies a count is an integer.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import log2, prod
from pathlib import Path
import re

from experiments.tilted_hexagon import parameters
from experiments.tilted_lifted import PLAN, bands, certificate as lifted, replay
from experiments.tilted_phases import certificate as previous
from experiments.tilted_swap import PRIMES, SELECTED
from experiments.tilted_trace_sieve_counts import hexagon_spans, up

CUT, MAX_SKIP, MAX_ORIENT = 12, 21, 6


def constants(b=30,h=15):
    """Smoothed main terms, character constants and combined endpoint."""
    R = parameters(prod(PRIMES),2**1024)[0]
    K = 24*R
    spans = hexagon_spans(b)
    Q = K*R*sum(spans)
    families = tuple((up(up(Q,36*g*63*b*b)*(h+1)**2,h*h),up(c*b*(h+1),2))
                     for g,c in ((1,4),(2,4),(3,3),(6,6)))
    W = up((12*K*63*b+R*spans[0])*(h+1)**2,9*63*b*h*h)
    return families,W


def _tag(p, exponent):
    # Nearest integer to log2(p^exponent/(p+1)), ties immaterial.
    return (p**(2*exponent)//(p+1)**2).bit_length()//2


def _advance(old,p,selected,position,cut):
    """Prepend p to the ordered lists of smaller primes.

    Each entry stores (principal numerator with denominator m^3, error).
    The key records selected failures, approximate size and first failed
    prime in the orientation prefix, or a sentinel after that prefix.
    """
    new = []
    count = int(p in selected)
    a = (p-1)//2
    k,l = _tag(p,2),_tag(p,3)
    for skip,source in enumerate(old):
        # If p is active it is now the largest. It uses one omission
        # whenever the budget is positive, leaving one fewer below it.
        q = 2 if skip else 1
        e = 2 if skip else p+1
        step = q*p**3
        out = {key:(A*step,B*e) for key,(A,B) in old[max(0,skip-1)].items()}
        # If p divides d, the omission budget stays the same. Treat no
        # extra divisor separately from the two choices of assignment.
        for (j,u,first),(A,B) in source.items():
            if j+count>cut:
                continue
            first = min(first,position)
            key = j+count,u+k,first
            x,y = out.get(key,(0,0))
            out[key] = x+p*a*A, y+a*B
            key = j+count,u+l,first
            x,y = out.get(key,(0,0))
            out[key] = x+2*a*A, y+2*a*B
        new.append(out)
    return new


@lru_cache(maxsize=2)
def _profiles(primes,selected,cut=CUT,skips=MAX_SKIP,orient=MAX_ORIENT):
    """Aggregate without making the real analytic estimates part of the key."""
    old = [{(0,0,orient+1):(1,1)} for _ in range(skips+1)]
    endpoints = {(0,orient+1):1}
    for pos,p in enumerate(primes):
        position = len(primes)-pos
        old = _advance(old,p,selected,position,cut)
        count = int(p in selected)
        step = (2*p+1)*((p-1)//2)
        nxt = {key:2*p*p*A for key,A in endpoints.items()}
        for (j,first),A in endpoints.items():
            if j+count <= cut:
                key = j+count,min(first,position)
                nxt[key] = nxt.get(key,0)+step*A
        endpoints = nxt
    # Every skip count describes exactly the same assignment partition.
    assert all(U.keys()==old[0].keys() for U in old)
    options = [(j,u,first,tuple(U[j,u,first] for U in old)) for j,u,first in old[0]]
    return options,endpoints


def bounds(prior, families=None, endpoint=None, *, primes=PRIMES, selected=SELECTED):
    """Combine valid bounds for the same row set. Use smooth Q,C pairs and W.

    The caller must pass the prime set, selected tests and matching
    population bounds for the row set whose area is being estimated.
    """
    primes,selected = tuple(sorted(primes)),tuple(sorted(selected))
    if (len(prior)!=len(selected)+1 or len(selected)<=CUT or
            not set(selected).issubset(primes) or len(primes)!=len(set(primes))):
        raise ValueError('incompatible failure counts or prime sets')
    if families is None or endpoint is None:
        if primes!=tuple(PRIMES):
            raise ValueError('supply the area, character and endpoint parameters')
        pairs,W = constants()
    family = tuple(pairs if families is None else families)
    if endpoint is not None:
        W = endpoint
    if not family or W<0 or any(min(Q,C)<0 for Q,C in family):
        raise ValueError('use nonnegative counting parameters')
    options,edges = _profiles(primes,selected)
    m = prod(primes)
    den = m**3
    tally = [[0]*(MAX_ORIENT+2) for _ in range(CUT+1)]
    # Round up once for each family and class. Error is already integral.
    for j,_,first,choices in options:
        tally[j][first] += sum(min(up(Q*A,den)+C*B for A,B in choices) for Q,C in family)
    for (j,first),A in edges.items():
        tally[j][first] += up(W*A,m*m)
    # Clean classes can use half their count after allowing all tied lifts.
    # Choose the orientation prefix length independently for each exact score.
    ties = [2**n*prod(p-1 for p in primes[:-n]) for n in range(1,MAX_ORIENT+1)]
    upper = [prior[j] for j in range(len(prior))]
    for j in reversed(range(CUT+1)):
        exact = min(up(sum((2 if first<=n else 1)*z for first,z in enumerate(tally[j])),2)+tie
                    for n,tie in enumerate(ties,1))
        upper[j] = min(upper[j],upper[j+1]+exact)
    return upper


def certificate():
    _,_,old = previous()
    tails = bounds(old['tails'])
    D = 2*parameters(prod(PRIMES),2**1024)[2]-2
    rows = list(bands(SELECTED,(17,19,23),PLAN,D))
    babies = sum(row[-1] for row in rows)
    giants = 0
    start = prior = 0
    limits = []
    for last,_,c,_ in PLAN:
        g = up(tails[start],2**360)
        limits.append(g)
        giants += (c-prior)*g*2**360
        prior,start = c,last+1
    return babies+giants,dict(babies=babies,giants=giants,tails=tails,limits=limits)


def exhaustive(primes,selected,cut,skips,orient):
    """Expand four labelled choices independently, even the two symmetric ones."""
    options,edges = _profiles(primes,selected,cut,skips,orient)
    got = {(j,u,first):list(costs) for j,u,first,costs in options}
    want = defaultdict(lambda: [(0,0)]*(skips+1))
    ends = Counter()
    seen = 0
    m = prod(primes)
    for choices in product(range(4),repeat=len(primes)):
        failed = [p for p,t in zip(primes,choices) if t]
        j = sum(p in selected for p in failed)
        if j>cut:
            continue
        seen += 1
        active = [p for p in reversed(primes) if p not in failed]
        first = next((i for i,p in enumerate(reversed(primes),1)
                      if p in failed and i<=orient),orient+1)
        u = sum(_tag(p,2 if t==1 else 3) for p,t in zip(primes,choices) if t)
        d = prod(failed)
        c1,c2 = [prod(p for p,t in zip(primes,choices) if t==s) for s in (2,3)]
        lifts = prod((p-1)//2 for p in failed)
        ends[j,first] += 2**len(active)*lifts*(m*m//(d*c1))
        row = want[j,u,first]
        for k in range(skips+1):
            scale = lifts*2**min(k,len(active))
            A,B = row[k]
            row[k] = (A+scale*(m**3//(d*d*c1*c2)),B+scale*prod(p+1 for p in active[k:]))
    assert want==got and ends==edges
    return seen


def example():
    return replay(2675005564502867)


def verify():
    cost,data = certificate()
    prior,old = lifted()
    assert data['babies']==old['babies']
    assert 9375*prior < 10000*cost < 9376*prior
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedPrefixDP.lean').read_text()
    table = source.split('-- BEGIN TAILS')[1].split('-- END TAILS')[0]
    rows = re.findall(r'\((\d+),0,(\d+),0\)',table)
    assert [(int(j),int(g)) for j,g in rows]==[(p[0],g) for p,g in zip(PLAN,data['limits'])]
    assert f'total = {cost}' in source
    print('fixed lifted schedule',log2(cost),'saving %',100*(1-cost/prior))
    print('limits',data['limits'])
    print('cost',cost)
    print('assigned branches checked',exhaustive((5,7,11,13,19,23),(11,19,23),3,8,3))
    factors,work,hits = example()
    assert factors==[50000047,53500061]
    assert [h for h in hits if h[-1]]==[(11,11,1,1,560637132,4061,1138501188,2675005564502867,True)]
    print('product-only replay',factors,work,hits)


if __name__=='__main__':
    verify()
