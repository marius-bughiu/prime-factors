"""Generate shifted signed rows and their initial giant powers at constant cost per output."""
from itertools import groupby
from math import gcd, prod
from operator import itemgetter

from experiments.tilted_direct import _basis, _descriptors, _ordered, _plan
from experiments.tilted_hexagon import extent, parameters, row_span


def missing_table(r):
    """Lookup by the product of two nonzero weights.

    Substitute y=a*x in a*x+b/x. For zero product a separate rule
    handles the case of one or both coefficients vanishing.
    """
    units = [(y, pow(y,-1,r)) for y in range(1,r)]
    table = [0]
    for c in range(1,r):
        seen = {(y+c*inv)%r for y,inv in units}
        table.append(next(w for w in range(r) if w not in seen))
    return table


def missing_value(table, a, b):
    r = len(table)
    if a%r==0 and b%r==0:
        return 1
    return table[a*b%r]


def _precisions(selected, outside, levels):
    """An extra selected digit lifts a prime. Other extra digits are external."""
    if levels is None:
        levels = ((),)*(len(selected)+1)
    if len(levels) != len(selected)+1 or set(outside).intersection(selected):
        raise ValueError('supply one precision per failure count and distinct outside primes')
    radices = []
    for digits in levels:
        all_digits = tuple(outside)+tuple(digits)
        extra = tuple(_ordered(all_digits)) if all_digits else ()
        lifted = tuple(r for r in extra if r in selected)
        if any(r%4 != 3 for r in lifted):
            raise ValueError('use 3 mod 4 primes for the two-center lift')
        radices.append((lifted,tuple(r for r in extra if r not in selected)))
    negative = {r for lifted,_ in radices for r in lifted}
    return radices,negative


def _setup(ps, selected, m, modulus, work, lifted=(), negative=()):
    basis, tables = [], {}
    for r in ps:
        size = r*r if r in lifted else r
        basis.append(_basis(modulus,r*r*(size if r in selected else 1)))
        if r in selected:
            squares = {x*x % r for x in range(r)}
            tables[r] = (pow((m//r)**2,-1,size), squares, size, -1 if r in negative else 1)
    basis.append(_basis(modulus,24))
    work['label_inverses'] += len(basis) + len(selected)
    return basis,tables


def _sides(unsigned, requirements, pivot, flip_at_zero, work):
    """Split the union of allowed sign assignments by the one pivot bit.

    Each nonempty side has constant reflection, so we only maintain one
    running modular power. The constrained bit is absent from the walk.
    """
    if pivot is None:
        yield 0, _plan(unsigned, requirements, work)
        return
    assert unsigned[pivot]
    required = list(requirements)
    reduced = list(unsigned)
    reduced[pivot] = 0
    rest = [item for item in required if item is None or item[0] != pivot]
    for bit in (False,True):
        allowed = [None] if (pivot,bit) in required else rest
        if allowed:
            yield int(bit ^ flip_at_zero), _plan(reduced,allowed,work)


def _shifted_group(n,P,L,D,modulus,ps,basis,tables,key,requirements,power,work,external=()):
    a,t,unsigned = key
    work['groups'] += 1
    work['zero_digits'] += unsigned.count(0)
    pivot = next((i for i,r in enumerate(ps) if r in tables and r%4==3 and a%r),None)
    bad = sum(a%r==0 for r in tables)
    top = max(a*n+t*P*P,a*P*P+t*n)//P
    upper = top-L*D, L-1-top
    weight = a+t*n
    # Each new digit depends on the public weights only. All Gray
    # steps are zero there because their CRT basis includes these primes.
    fixed = sum(basis_r*missing_value(table,a,t*n) for basis_r,table in external)
    if external:
        work['outside_lookups'] += len(external)
    values,steps = {},{}
    flip_at_zero = False
    for i,c in enumerate(unsigned):
        if not c:
            continue
        r = ps[i]
        if r in tables and a%r:
            co_inv,squares,size,eta = tables[r]
            d,rem = divmod(c*c-4*a*t*n,r*r)
            assert rem == 0
            d = d*co_inv%size
            g = pow(48*c,-1,size)
            work['local_inverses'] += 1
            pair = (c-L*(d*g+eta*int(g%r not in squares)),
                    -c-L*(-d*g+eta*int((-g)%r not in squares)))
            if i == pivot:
                flip_at_zero = g%r not in squares
        else:
            # At a failed prime any lift is allowed, including zero.
            pair = (c,-c)
        values[i] = tuple(basis[i]*v%modulus for v in pair)
        if i != pivot:
            d = (values[i][1]-values[i][0])%modulus
            assert d
            # One pair for each direction of the bit change. Index by
            # whether the normalized label wraps around its upper end.
            steps[i] = ((d,power(-d),power(modulus-d)),
                        (modulus-d,power(d-modulus),power(d)))
            work['setup_powers'] += 4

    for flip,(order,mask,start) in _sides(unsigned,requirements,pivot,flip_at_zero,work):
        sign = 1-2*flip
        cap = upper[flip]
        # Negating all labels flips every active bit. At the pivot the
        # oriented bit is fixed, even when both branches are nonempty.
        signs = mask ^ start ^ (start>>1)
        if flip:
            signs ^= (1<<len(order))-1
        value = basis[-1]*(sign*weight%24) + sign*fixed
        if pivot is not None:
            value += values[pivot][flip_at_zero]
        value += sum(values[i][(signs>>j)&1] for j,i in enumerate(order))
        F = cap-(cap-value)%modulus
        initial = power(sign*weight-F)
        work['setup_powers'] += 1
        work['walks'] += 1
        work['outputs'] += 1
        yield a,t,bad,sign,F,initial
        for k in range(start+1, 1<<len(order)):
            bit = k & -k
            j = bit.bit_length()-1
            step = steps[order[j]][bool(signs & bit)]
            F += step[0]
            wrap = F>cap
            if wrap:
                F -= modulus
            initial = initial*step[1+wrap]%n
            signs ^= bit
            work['gray_steps'] += 1
            work['power_products'] += 1
            work['outputs'] += 1
            yield a,t,bad,sign,F,initial


def shifted_rows(n,primes,P,selected,base,work,*,outside=(),levels=None,stretch=None,bins=1):
    """Emit (a,t,bad,σ,F,u^(σ(a+tN)−F) mod n) for each distinct original row.

    Decode the original trace as σ(F+L(offset+y)). Base selection and
    certification, table construction and all extra chunks are separate.
    Each optional outside prime adds a nonzero digit to the baby table.
    bins>1 shortens each interval before reflection and translation.
    levels[d] selects the extra prime digits on rows with d failures.
    A selected prime in any level uses the −1 alternate shift at every level.
    """
    ps = _ordered(primes)
    m = prod(ps)
    if P<=0 or not (P*P<=2*n<2*P*P) or gcd(n,12*m)!=1 or gcd(m,24)!=1:
        raise ValueError('check the public size and unit conditions first')
    if not set(selected).issubset(ps) or len(set(selected))!=len(selected) or gcd(base,n)!=1:
        raise ValueError('select distinct primes dividing m and use a unit base')
    R,L,H = parameters(m,P) if stretch is None else extent(m,P,n,stretch)
    radices,negative = _precisions(selected,outside,levels)
    prepared = {}
    seen = {}
    for lifted,extras in dict.fromkeys(radices):
        if gcd(prod(extras),L*n)!=1:
            raise ValueError('outside primes must be coprime to the stride and product')
        modulus = L*prod(selected)*prod(lifted)*prod(extras)
        basis,tables = _setup(ps,selected,m,modulus,work,lifted,negative)
        external = []
        for r in extras:
            if r not in seen:
                seen[r] = missing_table(r)
                work['outside_inverses'] += r-1
                work['outside_visits'] += (r-1)**2
            external.append((_basis(modulus,r),seen[r]))
            work['label_inverses'] += 1
        prepared[lifted,extras] = modulus,basis,tables,external
    inverse = pow(base,-1,n)
    work['base_inverses'] += 1
    def power(e):
        return pow(base,e,n) if e>=0 else pow(inverse,-e,n)
    descriptors = sorted(_descriptors(n,ps,m,work,stretch=stretch),key=itemgetter(0))
    for key,group in groupby(descriptors,key=itemgetter(0)):
        bad = sum(key[0]%r==0 for r in selected)
        modulus,basis,tables,external = prepared[radices[bad]]
        D = 2*H-2
        if bins != 1:
            _,D = row_span(*key[:2],R,H,stretch or 1,bins)
            work['radius_checks'] += 1
        yield from _shifted_group(n,P,L,D,modulus,ps,basis,tables,key,
                                 (req for _,req in group),power,work,external)


def control(n,P,primes,selected,base=2,*,outside=(),levels=None,stretch=None,bins=1):
    """Reconstruct each unshifted row and check the sign, CRT shifts and power."""
    from collections import Counter
    from experiments.tilted_orientation import public_rows
    from experiments.tilted_pivot import orient
    from experiments.tilted_trace_schedule import local_images
    m = prod(primes)
    radices,negative = _precisions(selected,outside,levels)
    if m>100000:
        raise ValueError('small controls only')
    work = Counter()
    L,H,rows = public_rows(n,primes,P,Counter(),hexagon=True,stretch=stretch)
    images = local_images(selected)
    R = (parameters(m,P) if stretch is None else extent(m,P,n,stretch))[0]
    for a,t,bad,sign,F,power in shifted_rows(n,primes,P,selected,base,work,outside=outside,
                                             levels=levels,stretch=stretch,bins=bins):
        _,D = row_span(a,t,R,H,stretch or 1,bins)
        lifted,extras = radices[bad]
        M = prod(selected)*prod(lifted)*prod(extras)
        upper = max(a*n+t*P*P,a*P*P+t*n)//P - L*D
        C = upper-(upper-sign*F)%L
        assert rows.pop((a,t,C-L*(2*H-2-D)))
        sigma,h,_ = orient(a,C,D,images)
        assert sigma==sign and bad==sum(a%r==0 for r in selected)
        Z,rem = divmod(sign*C-F,L)
        Z -= h
        assert not rem and 0<=Z<M
        diff, rem = divmod(C*C-4*a*t*n,m*m)
        assert not rem
        for r in selected:
            if a%r:
                size = r*r if r in lifted else r
                eta = -1 if r in negative else 1
                g = pow(sign*48*C,-1,size)
                assert Z%size == (diff*g-h+eta*int(g%r not in images[r][0]))%size
        for r in extras:
            assert all((sign*F-a*j-t*n*pow(j,-1,r))%r for j in range(1,r))
        assert power==pow(base,sign*(a+t*n-C)+L*(h+Z),n)
    assert not rows and work['power_products']==work['outputs']-work['walks']
    return work


def factor_control(n):
    """Bounded signed replay. Neither the row construction nor the join reads factors."""
    from collections import Counter
    from experiments.tilted_pivot import pivot_labels
    from experiments.tilted_trace_band import exact
    from experiments.tilted_trace_schedule import local_images, up

    P, primes, selected, base = 2**26,(11,7,5),(11,7),2
    m, M = prod(primes),prod(selected)
    _,L,H = parameters(m,P)
    D = 2*H-2
    T = up(D+M,M)
    chunks = [1,min(2,T),T]
    widths = [up(T,c) for c in chunks]
    work, found, hits = Counter(),set(),[]
    v = pow(base,L,n)
    for h in range(1,T*M+1):
        if gcd(pow(v,h,n)-1,n)!=1:
            raise ValueError('small base did not pass the local order check')
        work['order_gcds'] += 1
    babies = {y:pow(v,y,n) for y in pivot_labels(local_images(selected),widths)}
    work['babies'] += len(babies)
    # A progression multiplier for each nontrivial chunk count.
    steps = [pow(v,-M*w,n) if c>1 else 1 for c,w in zip(chunks,widths)]
    for a,t,bad,sign,F,initial in shifted_rows(n,primes,P,selected,base,work):
        giant = initial
        for b in range(chunks[bad]):
            if b:
                giant = giant*steps[bad]%n
                work['extra_products'] += 1
            work['giants'] += 1
            for y,key in babies.items():
                g = gcd(giant-key,n)
                work['pair_gcds'] += 1
                if g==1:
                    continue
                x = b*M*widths[bad]+y
                trace = sign*(F+L*x)
                top = max(a*n+t*P*P,a*P*P+t*n)//P
                valid = top-L*(D+1)<trace<=top
                hits.append((a,t,bad,sign,F,x,trace,g,valid))
                if g<n:
                    found.add(g)
                elif valid:
                    exact(n,a,t,trace,work,found)
    return sorted(found | {n//f for f in found}),work,hits


if __name__ == '__main__':
    import json
    from pathlib import Path
    fixture = Path(__file__).resolve().parents[1] / 'benchmarks' / 'tilted-direct.json'
    for case in json.loads(fixture.read_text()):
        factors,work,hits = factor_control(int(case['n']))
        assert list(map(str,factors)) == case['factors']
        for field in ('slopes','groups','walks','outputs','setup_powers','power_products','giants','babies','pair_gcds'):
            assert work[field] == case[field]
        print('factor control',factors,work,hits)
