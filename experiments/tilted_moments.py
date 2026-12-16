"""One truncated series inverse and sibling products on a shared period tree."""
from collections import Counter
from unittest.mock import patch

from experiments import tilted_periods as periods
from experiments import wide_modulus as dense
from experiments.wide_modulus import multiply


def count_multiply(f, g, n, work):
    """Report packed products, extracted coefficients and input bytes."""
    if f and g:
        work['packed'] += 1
        work['packed_outputs'] += len(f)+len(g)-1
        width = max(1, ((min(len(f),len(g))*(n-1)**2).bit_length()+7)//8)
        work['packed_input_bytes'] += width*(len(f)+len(g))
    return multiply(f,g,n)


def initial(f, p, n, work):
    """Return d coefficients ending at [t^T] rev_T(f)/rev_d(p), d=deg(p)."""
    assert f and len(p)>=2 and p[-1]==1
    # T=max(deg(p)-1,len(f)-1). Remove initial zero padding during Newton.
    length = len(f)
    rev, inv = p[::-1], [1]
    while len(inv)<length:
        size = min(2*len(inv),length)
        err = count_multiply(rev[:size],inv,n,work)[:size]
        correction = [-x%n for x in err]+[0]*(size-len(err))
        correction[0] = (2+correction[0])%n
        inv = count_multiply(inv,correction,n,work)[:size]
        work['newton'] += 1
    raw = count_multiply(f[::-1],inv,n,work)[:length]
    d = len(p)-1
    return [0]*max(d-length,0) + raw[-d:]


def child(v, sibling, n, work):
    """Extract the middle of v times the reversed sibling, with no division."""
    e = len(sibling)-1
    assert 0<e<len(v)
    # A pair of leaves costs one scalar multiply-add per value.
    if len(v)==2:
        work['leaf_mults'] += 1
        return [(v[1]+sibling[0]*v[0])%n]
    return count_multiply(v,sibling[::-1],n,work)[e:len(v)]


def values(v, tree, n, work):
    """Finish a base period, including unpaired nodes in odd levels."""
    level = [v]
    for branches in reversed(tree[:-1]):
        nxt = []
        for j,h in enumerate(level):
            if 2*j+1 == len(branches):
                nxt.append(h)
            else:
                nxt.append(child(h,branches[2*j+1],n,work))
                nxt.append(child(h,branches[2*j],n,work))
        level = nxt
    return [h[0] for h in level]


def evaluate(f, root, n, work):
    """Use one series inversion and reuse every translated subtree."""
    def visit(h, t, offset):
        assert len(h)==len(t.poly)-1
        if t.tree is not None:
            yield from zip((i+offset for i in t.labels), values(h,t.tree,n,work))
            return
        yield from visit(child(h,t.moved,n,work),t.left,offset)
        right = child(h,t.left.poly,n,work)
        if t.offset:
            power = 1
            for i in range(len(right)-2,-1,-1):
                power = power*t.move%n
                right[i] = right[i]*power%n
                work['query_mults'] += 2
        yield from visit(right,t.right,offset+t.offset)
    yield from visit(initial(f,root.poly,n,work),root,0)


def compare(f, root, n, work):
    """Instrument the reference in a single-threaded replay, then check every value."""
    prior = Counter()
    def ordinary(a,b,m):
        return count_multiply(a,b,m,prior)
    def reduce(a,b,m):
        if len(a)>=len(b) and len(b)==2:
            prior['leaf_mults'] += len(a)
        return old_reduce(a,b,m)
    old_reduce = dense.monic_remainder
    with patch.object(dense,'multiply',ordinary), patch.object(dense,'monic_remainder',reduce), \
            patch.object(periods,'monic_remainder',reduce):
        before = list(periods.evaluate(f,root,n,prior))
    after = list(evaluate(f,root,n,work))
    assert before == after
    work.update({'prior_'+k:v for k,v in prior.items()})
    return after


def control(n=11433005050000273):
    """Run the same factor search with both evaluators, including the direct tree check."""
    return periods.control(n, evaluator=compare)


def newton_counts(d, length):
    """Packed products / outputs for inversion of a reversed degree-d polynomial."""
    k = (length-1).bit_length()
    if not k:
        return 0, 0
    # Stage s=1,2,...,2^(k-1) refines to t=min(2s,length).
    # Its products have lengths (min(d+1,t),s) and (s,t).
    u = min(k-1, (d+1).bit_length()-1)
    truncated = (2**(u+1)-2)+(k-1-u)*(d+1)+min(length,d+1)
    return 2*k, truncated + 2*(2**k-1) + (2**k-2+length) - 2*k


def price(cells, widths, degree):
    """Exact counts for these tree shapes and the supplied giant polynomial degree."""
    assert cells and len(cells)==len(widths) and min(widths)>0 and min(cells)>0 and degree>=0
    by_width = Counter()
    for a,w in zip(cells,widths):
        by_width[w] += a
    work = Counter()
    length = degree+1
    B = sum(a*w for w,a in by_width.items())
    pairs, outputs = newton_counts(B,length)
    work['packed'] = pairs+1
    work['packed_outputs'] = outputs+2*length-1

    def baseline(d, f, times):
        # The routine monic_remainder retains exactly min(d,f) coefficients.
        if f<=d:
            return
        if d==1:
            work['prior_leaf_mults'] += times*f
            return
        q = f-d
        pairs, outputs = newton_counts(d,q)
        work['prior_packed'] += times*(pairs+2)
        work['prior_packed_outputs'] += times*(outputs + 2*q-1 + f)

    def visit(a,b,times,moved=False):
        if not times:
            return
        f = min(a+b,length)
        baseline(a,f,times)
        baseline(b,f,times)
        if moved:
            work['prior_query_mults'] += 2*(min(b,f)-1)*times
            work['query_mults'] += 2*(b-1)*times
        if a+b==2:
            work['leaf_mults'] += 2*times
        else:
            work['packed'] += 2*times
            work['packed_outputs'] += 3*(a+b)*times

    baseline(B,length,1)
    groups = []
    for w,a in sorted(by_width.items()):
        groups.append(a*w)
        h = 1
        while h<a:
            pairs, tail = divmod(a,2*h)
            visit(h,h,w*pairs)
            if tail>h:
                visit(h,tail-h,w)
            h *= 2
        copies = 1
        while w>1:
            if w%2:
                visit((w-1)*a,a,copies,True)
                w -= 1
            w //= 2
            visit(a*w,a*w,copies,True)
            copies *= 2
    while len(groups)>1:
        groups.sort(reverse=True)
        a,b = groups.pop(),groups.pop()
        visit(a,b,1)
        groups.append(a+b)
    return work


def budget():
    from experiments.tilted_phases import certificate
    data = certificate()[2]
    return data['babies'], price(data['cells'],data['widths'],data['giants'])


if __name__ == '__main__':
    B, price_full = budget()
    print('full evaluation per baby', {k:v/B for k,v in price_full.items()})
    print(control())
