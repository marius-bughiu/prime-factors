"""Finite equal-work comparison of six specified signed binary split amounts.

The bounded census selects only distinct same-width primes at widths 4–10
whose product has double width. Candidate selection receives that product
alone. Known prime labels separately verify all budget successes. Each
positive reserve can also be charged to the ordinary bits of N. Each
negative reserve supplies the signed decomposition N = c + (N-c).

The common caps count integer square roots, including interval setup.
DP transitions and successful readout gcds are counted separately.
"""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt

from experiments.binary_split_square import BorrowTable, split_cost
from scripts.factor import primes_through


def intervals(n, c):
    """Integer z ranges, returned as intervals of residuals r=z-2c."""
    k = abs(c)
    if c == 1:
        low, high, roots = 2 * (isqrt(n - 1) + 1), isqrt((9*n-1)//2), 2
    elif c == -1:
        low, high, roots = 1, isqrt((n-1)//2), 1
    else:
        epsilon = 1 if c > 0 else -1
        lower = n * (k + 2*epsilon)**2 // 2
        low = 1 + (isqrt(lower) if lower else 0)
        high = isqrt((n*(1 + 2*epsilon*k)**2 - 1)//2)
        roots = 1 + bool(lower)
    windows = [(low, high)] if c > 0 else [(-high, -low), (low, high)]
    m = n - c
    return [(max(0, left-2*c), min(m-1, right-2*c)) for left,right in windows
            if max(0, left-2*c) <= min(m-1, right-2*c)], roots


def tables(n, c, budget, work):
    """Peel the fixed bottom bit(s), then reuse the existing 4-divisible table."""
    m = n-c
    modulus = 4 if c % 2 else 2
    u = m % modulus
    windows, charge = intervals(n, c)
    work['endpoint_roots'] += charge
    result = []
    for low, high in windows:
        low += (u-low) % modulus
        high -= (high-u) % modulus
        if low > high:
            continue
        if modulus == 4:
            table = BorrowTable(m, low, high, budget)
            decode = lambda r: r
        else:
            # For m=2x+1 and r=2y+1 the common low unit contributes zero
            # borrows. Multiplying x,y by four just appends two zero bits.
            table = BorrowTable(4*(m//2), 4*(low//2), 4*(high//2), budget)
            decode = lambda y: 2*(y//4) + 1
        work['dp_states'] += table.work['dp_states']
        work['dp_edges'] += table.work['dp_edges']
        result.append((table, decode))
    return result


def direct(n, c, budget):
    m = n-c
    windows, _ = intervals(n, c)
    mod = 4 if c % 2 else 2
    return [r for left,right in windows for r in range(left+(m-left)%mod, right+1, mod)
            if split_cost(m, r) <= budget]


def factor_labels(p, q, c):
    m = p*q - c
    labels = set()
    for a in range(-abs(c), abs(c)+1):
        if a and c % a == 0:
            b = c // a
            r = a*p+b*q-2*c
            if 0 <= r < m:
                labels.add(r)
    return labels


def read_row(n, c, r):
    z = r + 2*c
    d = z*z - 4*c*n
    if d < 0:
        return None, False
    root = isqrt(d)
    if root * root != d:
        return None, True
    assert (z + root) % 2 == 0
    f = gcd(n, (z + root) // 2)
    assert 1 < f < n
    return tuple(sorted((f, n//f))), True


def route(n, c, budget):
    """Build the public table and lazily decode rows in increasing residual order."""
    setup = Counter()
    table_list = tables(n, c, budget, setup)

    def visit():
        for table, decode in table_list:
            for i in range(table.total):
                before = table.work['unrank_edges']
                r = decode(table.unrank(i))
                factors, tested = read_row(n, c, r)
                yield r, factors, tested, table.work['unrank_edges'] - before

    return setup, visit()


def verify_route(n, p, q, c, budget):
    setup, stream = route(n, c, budget)
    rows = list(stream)
    assert [r for r, *_ in rows] == direct(n, c, budget)
    labels = factor_labels(p, q, c)
    m = n-c
    assert {r for r, f, _, _ in rows if f} == {r for r in labels if split_cost(m, r) <= budget}
    assert all(f == (p,q) for _,f,_,_ in rows if f)
    return setup, rows, min(split_cost(m, r) for r in labels)


def portfolio(routes, rowsets, budget):
    """Equal total integer roots, including endpoints, with cyclic scheduling."""
    work = Counter()
    lines = []
    for c in routes:
        setup, rows = rowsets[c][:2]
        work.update(setup)
        lines.append(iter(rows))
    spent = work['endpoint_roots']
    assert spent <= budget
    while lines:
        following = []
        for line in lines:
            if spent >= budget:
                return None, work
            item = next(line, None)
            if item is None:
                continue
            r, factors, root, edges = item
            work['unrank_edges'] += edges
            work['candidates'] += 1
            work['candidate_roots'] += root
            spent += root
            if factors:
                work['readout_gcds'] += 1
                return r, work
            following.append(line)
        lines = following
    return None, work


def census():
    routes = (1,-1,2,-2,3,-3)
    budgets = (0,1,2)
    root_caps = (8,16,32)
    policies = {'units': (1,-1), 'two': (2,-2), 'three': (3,-3)}
    frequencies = Counter()
    matched = {}

    primes = primes_through(1023)
    for h in range(4,11):
        group = [p for p in primes if p.bit_length() == h]
        for p,q in combinations(group,2):
            n = p*q
            if n.bit_length() != 2*h:
                continue
            frequencies['products'] += 1
            for b in budgets:
                rowsets = {c: verify_route(n,p,q,c,b) for c in routes}
                for c, (_, _, cost) in rowsets.items():
                    frequencies[b,c] += cost <= b
                    if c > 0:
                        frequencies[b,c,'all_three_from_original'] += cost + split_cost(n,c) <= b
                for cap in root_caps:
                    runs = {key: portfolio(rr,rowsets,cap) for key,rr in policies.items()}
                    units, _ = runs['units']
                    for key,(hit,work) in runs.items():
                        bucket = matched.setdefault((b,cap,key), Counter())
                        bucket.update(work)
                        bucket['hits'] += hit is not None
                        if key != 'units':
                            bucket['new_vs_units'] += hit is not None and units is None
                            bucket['lost_vs_units'] += hit is None and units is not None
    return frequencies, matched


def unfiltered(n, routes):
    """Same signed weighted-square lanes, retaining only interval and congruence."""
    streams = {}
    for c in routes:
        windows, roots = intervals(n, c)
        step = 4 if c % 2 else 2
        rs = [r for lo,hi in windows for r in range(lo+(n-c-lo)%step, hi+1, step)]
        def visit(amount=c, options=rs):
            for r in options:
                f, tested = read_row(n, amount, r)
                yield r, f, tested, 0
        streams[c] = Counter(endpoint_roots=roots), visit()
    return portfolio(routes, streams, 10**6)


def fixed_controls():
    # Exploratory choices among the cohort. The positive control requires
    # zero splits even when forming the reserve from the original integer.
    from experiments.binary_split_square import fermat, interval
    result = []
    for p,q,c,expected in [(569,991,3,2692),(631,1009,-2,257)]:
        n = p*q
        routes = (abs(c), -abs(c))
        costs = {s: min(split_cost(n-s,r) for r in factor_labels(p,q,s)) for s in (1,-1,c)}
        assert min(costs[1],costs[-1]) > 0 and costs[c] == 0
        if c > 0:
            assert split_cost(n,c) == 0
        found, work = portfolio(routes, {s: route(n,s,0) for s in routes}, 8)
        missed, unit_work = portfolio((1,-1), {s: route(n,s,0) for s in (1,-1)}, 8)
        assert found == expected and missed is None
        assert work['dp_edges'] + work['unrank_edges'] <= unit_work['dp_edges'] + unit_work['unrank_edges']
        plain, plain_work = unfiltered(n, routes)
        _, fermat_roots = fermat(n, *interval(n))
        result.append(dict(n=n,p=p,q=q,c=c,r=found,t=n-c-found,unit_and_target_costs=costs,
                           weighted=work,unit=unit_work,unsieved_weighted_r=plain,
                           unsieved_weighted=plain_work,matched_fermat_total_roots=2+fermat_roots))
    return result


if __name__ == '__main__':
    frequencies, matched = census()
    print('Products:', frequencies.pop('products'))
    for b in (0,1,2):
        print('Carry budget',b,'individual complete coverage in +1,-1,+2,-2,+3,-3 order:',
              [frequencies[b,c] for c in (1,-1,2,-2,3,-3)])
        print('Charging reserve formation on positive amounts 1,2,3:',
              [frequencies[b,c,'all_three_from_original'] for c in (1,2,3)])
    for key, data in matched.items():
        print(key,dict(sorted(data.items())))
    for control in fixed_controls():
        print('Selected zero-split control:', control)
