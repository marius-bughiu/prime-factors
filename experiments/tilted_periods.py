"""One polynomial subtree per width group, reused over translated periods."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from math import gcd, log2

from experiments.tilted_direct_shift import shifted_rows
from experiments.tilted_hexagon import parameters
from experiments.tilted_phases import certificate
from experiments.tilted_pivot import scored_residues
from experiments.tilted_trace_band import exact
from experiments.tilted_trace_schedule import local_images, up
from experiments.wide_modulus import multiply, monic_remainder, product_tree, values_on_tree


def tree_sum(n):
    """Sum of multiplication output degrees with adjacent pairs and odd carries."""
    total, h = 0, 1
    while h < n:
        tail = n % (2*h)
        total += n if tail > h else n-tail
        h *= 2
    return total


def account(cells, widths):
    """Count degrees, coefficient shifts and polynomial products, without building any."""
    assert cells and len(cells) == len(widths)
    by_width = Counter()
    for c, w in zip(cells, widths):
        by_width[w] += c
    assert min(by_width) >= 1 and min(by_width.values()) >= 1
    groups, work = [], Counter()
    for w, a in sorted(by_width.items()):
        groups.append(a*w)
        work['positions'] += a*w
        work['first_period'] += a
        work['products'] += a-1
        work['expanded_degree'] += w*tree_sum(a)
        work['shared_degree'] += tree_sum(a)
        u, copies = w, 1
        while u > 1:
            if u % 2:
                work['expanded_degree'] += copies*a*u
                work['shared_degree'] += a*u
                work['scaled_degrees'] += a
                work['query_coefficients'] += copies*a
                work['products'] += 1
                u -= 1
            work['expanded_degree'] += copies*a*u
            work['shared_degree'] += a*u
            work['scaled_degrees'] += a*(u//2)
            work['query_coefficients'] += copies*a*(u//2)
            work['products'] += 1
            u //= 2
            copies *= 2
    while len(groups) > 1:
        groups.sort(reverse=True)
        s = groups.pop()+groups.pop()
        groups.append(s)
        work['expanded_degree'] += s
        work['shared_degree'] += s
        work['products'] += 1
    work['balanced_degree'] = tree_sum(work['positions'])
    work['groups'] = len(by_width)
    work['shift_powers'] = work['products']-work['first_period']+1
    return work


def budget():
    data = certificate()[2]
    work = account(data['cells'], data['widths'])
    assert work['first_period'] == data['period'] and work['positions'] == data['babies']
    return work


def scale(coeff, c, n, work, variable):
    """Compute f(cX) or c^deg(f) f(X/c) by multiplying successive coefficients."""
    out = list(coeff)
    power = 1
    step = range(1,len(out)) if variable else range(len(out)-2,-1,-1)
    for i in step:
        power = power*c % n
        out[i] = out[i]*power % n
    work['query_mults' if variable else 'build_mults'] += 2*len(step)
    return out


@dataclass
class Node:
    poly: list
    # Leaf blocks use one ordinary product tree with labels in its point order.
    tree: object = None
    labels: object = None
    left: object = None
    right: object = None
    moved: object = None
    move: int = 1
    offset: int = 0


def build(first, q, M, n, work):
    """The right-hand child of a doubling is a reference to the left-hand child."""
    def join(left, right, jump):
        shifted = right.poly
        c = 1
        if jump:
            c = pow(q,jump,n)
            work['shift_powers'] += 1
            shifted = scale(shifted,c,n,work,False)
        poly = multiply(left.poly,shifted,n)
        work['shared_degree'] += len(poly)-1
        work['products'] += 1
        return Node(poly,left=left,right=right,moved=shifted,move=c,offset=M*jump)

    blocks = []
    for w, rows in sorted(first.items()):
        labels, points = zip(*rows)
        t = product_tree(points,n)
        work['shared_degree'] += tree_sum(len(rows))
        work['products'] += len(rows)-1
        root = Node(t[-1][0],tree=t,labels=labels)
        block = root
        reps = 1
        for bit in bin(w)[3:]:
            block = join(block,block,reps)
            reps *= 2
            if bit == '1':
                block = join(block,root,reps)
                reps += 1
        assert reps == w
        blocks.append(block)
    while len(blocks) > 1:
        blocks.sort(key=lambda t:len(t.poly),reverse=True)
        blocks.append(join(blocks.pop(),blocks.pop(),0))
    return blocks[0]


def evaluate(f, root, n, work):
    """Feed each shifted remainder to the same unshifted subtree."""
    def visit(r, t, offset):
        if t.tree is not None:
            vals = values_on_tree(r,t.tree,n)
            for x,y in zip(t.labels,vals):
                yield x+offset,y
            return
        yield from visit(monic_remainder(r,t.left.poly,n),t.left,offset)
        remainder = monic_remainder(r,t.moved,n)
        if t.offset:
            remainder = scale(remainder,t.move,n,work,True)
        yield from visit(remainder,t.right,offset+t.offset)
    yield from visit(monic_remainder(f,root.poly,n),root,0)


def control(n=12826000439000003, P=2**27, base=2, *, evaluator=evaluate):
    """A complete bounded search. Expanded-tree comparisons are outside the charges."""
    primes, selected, m, M = (11,7,5), (11,7), 385, 77
    _, L, H = parameters(m,P)
    D = 2*H-2
    T = up(D+M,M)
    chunks = [1,min(2,T),T]
    widths = [up(T,c) for c in chunks]
    work, found = Counter(), set()
    v = pow(base,L,n)
    q = pow(v,M,n)
    work['stride_powers'] += 2
    x = 1
    for _ in range(T*M):
        x = x*v%n
        work['order_products'] += 1
        work['order_gcds'] += 1
        if gcd(x-1,n) != 1:
            raise ValueError('control requires a base passing the local order check')
    first, babies, cells = defaultdict(list), {}, [0]*len(widths)
    for i,score in scored_residues(local_images(selected)):
        cells[score] += 1
        w = widths[score]
        x = pow(v,i,n)
        work['initial_baby_powers'] += 1
        first[w].append((i,x))
        for j in range(w):
            if j:
                x = x*q%n
                work['baby_products'] += 1
            babies[x] = i+j*M
    assert len(babies) == sum(w*a for w,a in zip(widths,cells))
    steps = [pow(q,-w,n) if c>1 else 1 for c,w in zip(chunks,widths)]
    work['step_powers'] += sum(c>1 for c in chunks)
    roots = {}
    for a,t,bad,sign,F,initial in shifted_rows(n,primes,P,selected,base,work):
        key = initial
        for b in range(chunks[bad]):
            if b:
                key = key*steps[bad]%n
                work['extra_products'] += 1
            work['giants'] += 1
            if key not in babies:
                roots[key] = None
                continue
            work['global_matches'] += 1
            x = b*M*widths[bad]+babies[key]
            trace = sign*(F+L*x)
            top = max(a*n+t*P*P,a*P*P+t*n)//P
            if top-L*(D+1)<trace<=top:
                exact(n,a,t,trace,work,found)
    points = list(roots)
    work['giant_roots'] += len(points)
    poly = product_tree(points,n)[-1][0] if points else [1]
    dag = build(first,q,M,n,work)
    values = dict(evaluator(poly,dag,n,work))
    assert len(values)==len(babies)
    hits = []
    for y,key in sorted((i,x) for x,i in babies.items()):
        g = gcd(values[y],n)
        work['evaluation_gcds'] += 1
        if g == n and not found:
            for z in points:
                g = gcd(key-z,n)
                work['refinement_gcds'] += 1
                if 1<g<n:
                    break
            assert 1<g<n
        if 1<g<n:
            hits.append((y,g))
            found.add(g)
    price = account(cells,widths)
    assert all(price[k]==work[k] for k in ('shift_powers','products','shared_degree'))
    assert work['build_mults']==2*price['scaled_degrees']
    assert work['query_mults']<=2*price['query_coefficients']
    # Uncharged independent comparison with the original product and remainder trees.
    tree = product_tree(list(babies),n)
    assert tree[-1][0] == dag.poly
    assert values == dict(zip(babies.values(),values_on_tree(poly,tree,n)))
    return sorted(found | {n//f for f in found}),work,price,hits


if __name__ == '__main__':
    cost = budget()
    print('full scale', cost)
    print('per baby', {k:v/cost['positions'] for k,v in cost.items()})
    print('shared products log2',log2(cost['products']))
    print('control',control())
