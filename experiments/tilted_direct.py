"""Generate distinct tilted triples from square slopes and local sign choices.

The ordinary comparison path is only imported in the bounded control.
Direct generation does not enumerate representatives or maintain a set of
completed triples. The sorted descriptors are smaller by up to 2**k.
"""
from collections import Counter
from itertools import groupby, product
from math import gcd, log2, prod
from operator import itemgetter

from experiments.sieve_forecast import primes_through
from experiments.tilted_hexagon import direction, extent, parameters
from experiments.tilted_orbits import _ordered


def _basis(modulus, factor):
    co = modulus//factor
    return co*pow(co,-1,factor)


def _descriptors(n, ps, m, work, *, stretch=None):
    """One unsigned key and one optional orientation requirement per slope."""
    inv12, invn = pow(12,-1,m), pow(n,-1,12*m)
    work['slope_inverses'] += 2
    choices = []
    for r in ps:
        scale = _basis(m,r)
        work['slope_inverses'] += 1
        table = []
        for x in range(1,(r+1)//2):
            inv = pow(x,-1,r*r)
            work['digit_inverses'] += 1
            y = n*inv % (r*r)
            table.append((x,y,(scale*x*x)%m))
        choices.append(table)
    for digits in product(*choices):
        key = sum(e for _,_,e in digits) % m
        s = (12*((key+1)*inv12 % m)-1)*invn % (12*m)
        a,t,steps = direction(m,s,stretch=1 if stretch is None else stretch)
        work['slopes'] += 1
        work['gauss_steps'] += steps
        unsigned, tied, required = [], True, None
        for i,(r,(x,y,_)) in enumerate(zip(ps,digits)):
            mod = r*r
            c = (a*x+t*y)%mod
            h = min(c,(-c)%mod)
            unsigned.append(h)
            if tied and x!=y%r:
                tied = False
                # A nonzero label has two distinct signs. At a zero
                # label either root sign has the same output digit.
                if h:
                    required = (i,(c!=h) ^ (x>y%r))
                else:
                    work['zero_pivots'] += 1
        work['all_tied'] += int(tied)
        work['local_labels'] += len(ps)
        yield (a,t,tuple(unsigned)), required


def _plan(unsigned, requirements, work):
    """Return bit positions, initial sign mask and first allowed Gray index.

    A requirement (i,bit) is one literal. Their union excludes the subcube
    where every literal is false. Use these bits as the most significant
    ones, so the forbidden assignments are precisely the first Gray block.
    """
    required = {}
    free = False
    for literal in requirements:
        if literal is None:
            free = True
        else:
            i,bit = literal
            if i in required and required[i] != bit:
                free = True
                work['conflicts'] += 1
            required[i] = bit
    active = [i for i,h in enumerate(unsigned) if h]
    if free:
        work['unrestricted'] += 1
        return active,0,0
    assert required and all(unsigned[i] for i in required)
    unconstrained = [i for i in active if i not in required]
    order = unconstrained + list(required)
    mask = sum(1<<j for j,i in enumerate(order) if i in required and not required[i])
    work['literals'] += len(required)
    work['multiple_literals'] += len(required)>1
    return order,mask,1<<len(unconstrained)


def _group(n,P,L,H,crt,key,literals,work):
    a,t,unsigned = key
    order,mask,start = _plan(unsigned,literals,work)
    work['groups'] += 1
    work['zero_digits'] += len(unsigned)-len(order)
    # The canonical bottom for a trace class is in the interval
    # (upper-L, upper], including when the weights or upper are negative.
    upper = max(a*n+t*P*P,a*P*P+t*n)//P-L*(2*H-2)
    signs = mask ^ start ^ (start>>1)
    terms = [crt[i]*unsigned[i] % L for i in order]
    base = crt[-1]*((a+t*n)%24)
    base += sum(-e if signs>>j & 1 else e for j,e in enumerate(terms))
    label = upper-(upper-base)%L
    # Each step flips one sign. Maintain each signed increment separately.
    delta = [((2 if signs>>j & 1 else -2)*e)%L for j,e in enumerate(terms)]
    work['outputs'] += 1
    yield a,t,label
    for k in range(start+1, 1<<len(order)):
        j = (k & -k).bit_length()-1
        label += delta[j]
        if label>upper:
            label -= L
        # A nonzero local digit at an odd prime has distinct signs.
        delta[j] = L-delta[j]
        work['gray_steps'] += 1
        work['outputs'] += 1
        yield a,t,label


def direct_rows(n, primes, P, work, *, stretch=None):
    """Generate each (a,t,C) of the hexagon search exactly once."""
    ps = _ordered(primes)
    m = prod(ps)
    if P<=0 or not (P*P<=2*n<2*P*P) or gcd(n,12*m)!=1 or gcd(m,24)!=1:
        raise ValueError('check the public size and unit conditions first')
    _,L,H = parameters(m,P) if stretch is None else extent(m,P,n,stretch)
    crt = [_basis(L,r*r) for r in ps]+[_basis(L,24)]
    work['label_inverses'] += len(crt)
    descriptors = sorted(_descriptors(n,ps,m,work,stretch=stretch),key=itemgetter(0))
    for key,group in groupby(descriptors,key=itemgetter(0)):
        yield from _group(n,P,L,H,crt,key,(literal for _,literal in group),work)


def control(n,P,primes,*,stretch=None):
    """Compare every generated triple with direct lane enumeration on small m."""
    from experiments.tilted_orientation import public_rows
    if prod(primes)>100000:
        raise ValueError('small controls only')
    old, work = Counter(), Counter()
    _,_,expected = public_rows(n,primes,P,old,hexagon=True,stretch=stretch)
    got = list(direct_rows(n,primes,P,work,stretch=stretch))
    assert len(got)==len(expected) and set(got)==expected.keys()
    assert work['slopes']==prod((p-1)//2 for p in primes)
    assert work['outputs']==work['gray_steps']+work['groups']==len(got)
    assert work['gauss_steps']>=old['gauss_steps']
    return old['outputs'],work


def cost(primes=None):
    """Integer upper bounds, including one comparison-merge pass per level."""
    ps = _ordered(primes_through(307)[2:] if primes is None else primes)
    if 3 in ps:
        raise ValueError('use a modulus coprime to 24')
    m = prod(ps)
    k = len(ps)
    slopes = prod((p-1)//2 for p in ps)
    inverses = sum((p-1)//2 for p in ps)
    bound = (65*(6*m)**2).bit_length()+1
    passes = (slopes-1).bit_length()
    return dict(slopes=slopes,local_labels=k*slopes,gauss_steps=bound*slopes,
                merge_comparisons=passes*slopes,digit_inverses=inverses,
                other_inverses=2*k+3,shifted_setup_powers=(4*k+2)*slopes)


if __name__ == '__main__':
    for n,P in ((2605801920100037,2**26),(173153,512),(1583**2,2048),(2296933,2048)):
        for primes in ((11,7,5),(13,11,7,5),(17,13,11,7,5)):
            if gcd(n,prod(primes))==1:
                count,work = control(n,P,primes)
                print(n,primes,'original',count,dict(work))
    for ps in (primes_through(307)[2:], [r for r in primes_through(311)[2:] if r not in (17,41)]):
        print('primes',len(ps),'log2 symbolic costs', {k:log2(v) for k,v in cost(ps).items()})
