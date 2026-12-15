"""Product-only tilted trace search. Run with python3 -m experiments.tilted_trace_batch.

The restricted search assumes n=pq with primes p<=q<=cap, gcd(n,6m)=1,
gcd(m,6)=1 and cap>sqrt(n) for nonsquares. Only the test harness sees p,q.
Each call tests one base. A retry is an unresolved outcome, never a split.
The optional probe budget charges each order, stripping, polynomial and
refinement gcd and each quadratic. Setup and tree costs are reported separately.
"""
from collections import Counter
from math import gcd, isqrt, prod

from experiments import wide_modulus as poly
from experiments.collision_packed_tables import observe_backend
from experiments.collision_sign_orbits import FixedBasePowers
from experiments.powered_order import prime_powers
from experiments.tilted_trace_band import exact, layout, search as direct
from scripts.factor import primes_through


class Ladder(FixedBasePowers):
    """Reuse the fixed-base ladder with arbitrary public base and lazy inverse."""

    def __init__(self, base, n):
        self.modulus = n
        self.tables = ([base % n], [])
        self.squares = self.products = 0

    def get(self, exponent):
        if exponent < 0 and not self.tables[1]:
            self.tables[1].append(pow(self.tables[0][0], -1, self.modulus))
        return super().get(exponent)


def evaluate(n, roots, points, work, crosscheck):
    """One packed product polynomial and a monic multipoint remainder tree."""
    work['polynomial_roots'] += len(roots)
    work['points_evaluated'] += len(points)
    work['other_reductions'] += len(roots)+len(points)  # leaf constants
    with observe_backend(work):
        work['phase'] = 'roots'
        polynomial = poly.product_tree(roots, n)[-1][0]
        work['phase'] = 'points_and_evaluation'
        values = poly.values_at(polynomial, points, n)
    work.pop('phase')
    # values_at builds the binary point tree and does the remainder descent.
    work['points_packed'] += len(points)-1
    work['evaluation_packed'] += work.pop('points_and_evaluation_packed', 0)-(len(points)-1)
    if crosscheck:  # an independent verification pass, excluded from all charges
        assert values == [prod(x-y for y in roots) % n for x in points]
    return values


def search(n, m, cap, u, *, threshold=None, max_steps=None, crosscheck=False):
    """Recover a pair, or return an explicit retry or budget result."""
    if n < 4 or cap < 2 or not 0 <= u < n or (max_steps is not None and max_steps < 0):
        raise ValueError('invalid product, cap, base or probe budget')
    work, details = Counter(), {}
    ladders = []
    work['square_roots'] = 1
    S = isqrt(n)

    def finish(route, factor=None):
        work['power_products'] = sum(z.products for z in ladders)
        work['power_squares'] = sum(z.squares for z in ladders)
        work['base_inverses'] = sum(bool(z.tables[1]) for z in ladders)
        work['scalar_modular_products'] = sum(work[k] for k in (
            'power_products', 'power_squares', 'order_products', 'recurrences', 'scalar_products'))
        work['packed_products'] = sum(work[k] for k in (
            'roots_packed', 'points_packed', 'evaluation_packed'))
        work['total_gcds'] = sum(v for k, v in work.items() if k.endswith('_gcds'))
        if factor is not None:
            assert 1 < factor < n and n % factor == 0
            work['cofactor_divisions'] += 1
            factors = sorted((factor, n//factor))
        else:
            factors = []
        return dict(route=route, factors=factors, work=work, **details)

    def charge():
        if max_steps is not None and work['steps'] >= max_steps:
            return False
        work['steps'] += 1
        return True

    if S*S == n:
        return finish('square', S)
    if u == 0:
        return finish('retry')
    if cap <= S:
        raise ValueError('the promised cap must exceed the square root')
    work['base_gcds'] += 1
    common = gcd(u, n)
    if common > 1:
        return finish('base_gcd', common)
    K, L, H, rows = layout(n, m, True, work, cap)
    if threshold is None:
        threshold = 1+isqrt((2*cap-1)//H)  # ceil(sqrt(2*cap/H))
        work['setup_quotients'] += 1
        work['setup_roots'] += 1
    if threshold < 1:
        raise ValueError('threshold must be positive')
    details.update(K=K, L=L, H=H, B=threshold)
    powers = Ladder(u, n)
    ladders.append(powers)
    v = value = powers.get(L)
    found = set()
    for h in range(1, 2*H+1):
        if not charge():
            return finish('budget')
        if h > 1:
            value = value*v % n
            work['order_products'] += 1
        g = gcd(value-1, n)
        work['order_gcds'] += 1
        if g == 1:
            continue
        details['h'] = h
        if g < n:
            return finish('order_gcd', g)
        # w^L=1. Strip only prime factors of the known public stride.
        w = Ladder(powers.get(h), n)
        ladders.append(w)
        d = L
        for r in prime_powers(L, work):
            while True:
                k, rem = divmod(d, r)
                work['strip_divisions'] += 1
                if rem:
                    break
                if not charge():
                    return finish('budget')
                g = gcd(w.get(k)-1, n)
                work['strip_gcds'] += 1
                if g == 1:
                    break
                if g < n:
                    return finish('strip_gcd', g)
                d = k
        # Both local orders now equal d, so d² | (p-1)(q-1).
        details['d'] = d
        if d < threshold:
            return finish('retry')
        low, stride = 2*S+1, d*d
        start = low + (n+1-low) % stride
        work['sum_reductions'] += 1
        for T in range(start, 2*cap+1, stride):
            if not charge():
                return finish('budget')
            work['sum_candidates'] += 1
            exact(n, 1, 1, T, work, found)
            if found:
                details['sum'] = T
                return finish('shared_sum', min(found))
        raise AssertionError('no sum for the promised pair')

    # Passing every local order test makes the H folded keys distinct at
    # either prime. A globally equal giant needs only one signed radius.
    babies = {2: 0}
    if H > 1:
        first = (v+powers.get(-L)) % n
        babies[first] = 1
        older, last = 2, first
        for i in range(2, H):
            older, last = last, (first*last-older) % n
            babies[last] = i
            work['recurrences'] += 1
    assert len(babies) == H
    work['baby_keys'] += len(babies)
    traces, unmatched = {}, {}
    for a, t, C in rows.values():
        e = abs(a+t*n-C)
        if e not in traces:
            traces[e] = (powers.get(e)+powers.get(-e)) % n
            work['giant_powers_paired'] += 1
        key = traces[e]
        work['lookups'] += 1
        if key not in babies:
            unmatched[key] = None  # repeated roots have identical prime support
            work['unmatched_rows'] += 1
            continue
        work['equal_traces'] += 1
        i = babies[key]
        for T in ((C+L*i, C-L*i) if i else (C,)):
            if not charge():
                return finish('exact', min(found)) if found else finish('budget')
            exact(n, a, t, T, work, found)
    if found:
        return finish('exact', min(found))
    assert unmatched
    points, roots = list(babies), list(unmatched)
    values = evaluate(n, roots, points, work, crosscheck)
    for x, value in zip(points, values):
        if not charge():
            return finish('budget')
        g = gcd(value, n)
        work['evaluation_gcds'] += 1
        if g == 1:
            continue
        details['radius'] = babies[x]
        if g < n:
            return finish('polynomial', g)
        work['saturated_values'] += 1
        for y in roots:
            if not charge():
                return finish('budget')
            g = gcd(x-y, n)
            work['refinement_gcds'] += 1
            assert g != n
            if g > 1:
                return finish('refinement', g)
        raise AssertionError('a saturated value must have a proper gcd')
    raise AssertionError('no true trace for the promised pair')


def grid():
    primes = [p for p in primes_through((1 << 17)-1) if p >= (1 << 16)]
    sample = primes[::len(primes)//24][:24]
    pairs = [(p, q) for p in sample for q in sample if p <= q and p*q >= 1 << 33]
    assert len(pairs) == 168 and sum(p == q for p, q in pairs) == 13
    return pairs


def controls():
    """Branch controls chosen for coverage. They are not a success-rate sample."""
    # n, bits, base, expected route, steps, nontrivial output, other checks
    cases = (
        (9006579409, 17, 1, 'square', 0, [94903, 94903], {}),
        (8633, 7, 0, 'retry', 0, [], {}),
        (8633, 7, 89, 'base_gcd', 0, [89, 97], {}),
        (8633, 7, 3, 'order_gcd', 2, [89, 97], {'h': 2}),
        (14351, 7, 2, 'strip_gcd', 3, [113, 127], {'h': 1}),
        (14351, 7, 16, 'retry', 7, [], {'d': 7, 'B': 16}),
        (141877, 9, 110, 'shared_sum', 7, [337, 421], {'d': 84, 'B': 32, 'sum': 758}),
        (40576891, 13, 2, 'refinement', 14, [6367, 6373], {'H': 4, 'radius': 2}),
        (159493, 9, 2, 'polynomial', 4, [349, 457], {'radius': 0}),
        # A separate 34-bit product outside the 168-product grid.
        (9755060179, 17, 2, 'polynomial', 105, [84913, 114883], {'H': 48, 'radius': 8}),
        (8680802329, 17, 2, 'polynomial', 140, [70877, 122477], {'H': 61, 'radius': 17}),
        (8722829831, 17, 2, 'exact', 126, [68087, 128113], {'H': 61}),
    )
    for n, bits, u, route, steps, expected, extra in cases:
        r = search(n, 7, 1 << bits, u, max_steps=steps, crosscheck=True)
        assert r['route'] == route and r['factors'] == expected, (n, r)
        assert r['work']['steps'] == steps and all(r[k] == v for k, v in extra.items())
        if route == 'shared_sum':
            assert r['work']['sum_candidates'] <= r['H']
            assert all((p-1) % r['d'] == 0 for p in expected)
        if route == 'refinement':
            assert r['work']['saturated_values'] == 1 and r['work']['refinement_gcds'] == 3
        if n == 159493:
            assert r['work']['equal_traces'] == 1 and r['work']['exact_hits'] == 0
        if steps and route != 'exact':
            short = search(n, 7, 1 << bits, u, max_steps=steps-1, crosscheck=True)
            assert short['route'] == 'budget' and short['work']['steps'] == steps-1
            assert not short['factors']
        print('control', n, 'base', u, r)


def main():
    pairs = grid()
    controls()
    baseline, comparison = Counter(), Counter()
    for u in (1, 2, 3, 5, 11):
        totals, routes = Counter(), Counter()
        max_steps = 0
        for p, q in pairs:
            n = p*q
            r = search(n, 7, 1 << 17, u, crosscheck=True)
            w, route = r['work'], r['route']
            assert all(v >= 0 for v in w.values())
            assert w['steps'] == sum(w[k] for k in (
                'order_gcds', 'strip_gcds', 'quadratics', 'evaluation_gcds', 'refinement_gcds'))
            routes[route] += 1
            max_steps = max(max_steps, w['steps'])
            if u == 1 and p != q:
                assert route == 'retry' and r['d'] == 1 and not r['factors']
            else:
                assert r['factors'] == [p, q]
            if p == q:
                assert route == 'square' and w['steps'] == w['total_gcds'] == 0
                continue
            peak = max(totals['peak_operand_bytes'], w['peak_operand_bytes'])
            totals.update(w)
            totals['peak_operand_bytes'] = peak
            if u == 2:
                factors, before, _ = direct(n, 7, True, cap=1 << 17)
                assert factors == r['factors']
                baseline.update(before)
                difference = w['scalar_modular_products'] - before['modular_products']
                comparison[(difference > 0) - (difference < 0)] += 1

        expected = {1: (0, 0, 0, 155, 7, 5425, 0, 2480),
                    2: (58, 97, 0, 0, 166, 64063, 17239, 14105),
                    3: (58, 97, 0, 0, 166, 64063, 17239, 14099),
                    5: (57, 87, 11, 0, 158, 58954, 15109, 13037),
                    11: (58, 97, 0, 0, 166, 64063, 17239, 14110)}
        actual = (routes['exact'], routes['polynomial'], routes['order_gcd'], routes['retry'],
                  max_steps, totals['scalar_modular_products'], totals['packed_products'],
                  totals['total_gcds'])
        assert routes['square'] == 13 and actual == expected[u], (u, actual)
        print('base', u, 'grid routes', dict(routes), 'max steps', max_steps,
              'nonsquare work', dict(totals))
    assert (baseline['pairs'], baseline['modular_products'], comparison[-1]) == (34398, 78551, 155)
    print('base 2 direct nonsquare work', dict(baseline), 'scalar-only comparison', dict(comparison))


if __name__ == '__main__':
    main()
