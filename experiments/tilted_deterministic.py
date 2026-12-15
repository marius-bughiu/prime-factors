"""Finite deterministic base selection for the tilted trace experiment.

Run with python3 -m experiments.tilted_deterministic.
The inputs are n=pq, a public cap for p and q, m and an inclusive prime
base interval. No prime factors or orders are inputs. Exhaustion is explicit.
The selector and any subsequent single-base search have separate counters.
A handoff deliberately charges two layouts, two base gcds and two attempts
at u^L. Cross-checks are independent of all reported operation counts.
"""
from collections import Counter
from math import gcd, isqrt

from experiments.powered_order import prime_powers
from experiments.tilted_trace_band import exact, layout
from experiments.tilted_trace_batch import Ladder, grid, search as batch


def prime_bases(first, last, work):
    """Trial division is enough here. Charge every base-generation test."""
    for u in range(first, last+1):
        work['prime_candidates'] += 1
        t = 2
        while t*t <= u:
            work['prime_trial_tests'] += 1
            if u % t == 0:
                break
            t += 1
        else:
            yield u


def short_power(v, n, span, work):
    """Find a positive h<=span with v^h=1 modulo n, if one exists."""
    width = 1+isqrt(span-1)
    work['bsgs_roots'] += 1
    babies, x = {}, 1
    for j in range(width):
        # The largest exponent gives the smallest positive h in this block.
        babies[x] = j
        x = x*v % n
        work['bsgs_writes'] += 1
        work['bsgs_products'] += 1
    work['bsgs_entries'] += len(babies)
    stride = x
    for right in range(width, span+width, width):
        if right > width:
            x = x*stride % n
            work['bsgs_products'] += 1
        work['bsgs_lookups'] += 1
        j = babies.get(x)
        if j is not None and right-j <= span:
            return right-j
    return None


def factor_known(value, label, work):
    """Only trial-divide the public stride or a returned short exponent."""
    trial = Counter()
    primes = prime_powers(value, trial)
    work[label+'_factorizations'] += 1
    for key, count in trial.items():
        work[label+'_'+key] += count
    return set(primes)


def strip(n, powers, multiple, primes, work):
    """A failed division at r fixes the r-adic order at both primes."""
    d = multiple
    for r in sorted(primes):
        while True:
            k, rem = divmod(d, r)
            work['strip_divisions'] += 1
            if rem:
                break
            g = gcd(powers.get(k)-1, n)
            work['strip_gcds'] += 1
            if g == 1:
                break
            if g < n:
                return None, g
            d = k
    return d, None


def search(n, m=7, cap=1 << 17, first=2, last=31, *, crosscheck=False):
    """Try every prime in [first,last] in order and retain all equal orders."""
    if not (n >= 4 and cap > 1 and 2 <= first <= last < n):
        raise ValueError('invalid product, cap or prime base interval')
    w, history, info = Counter(), [], {}
    S = isqrt(n)
    w['square_roots'] += 1

    def finish(route, factor=None, delegated=None):
        w['scalar_modular_products'] = w['base_squares']+w['base_products']+w['bsgs_products']
        w['total_gcds'] = sum(v for k, v in w.items() if k.endswith('_gcds'))
        if delegated is not None:
            factors, extra = delegated['factors'], delegated['work']
        else:
            extra, factors = Counter(), []
            if factor is not None:
                assert 1 < factor < n and n % factor == 0
                factors = sorted((factor, n//factor))
                w['cofactor_divisions'] += 1
        return dict(route=route, factors=factors, history=history, selector=w, batch=extra, **info)

    if S*S == n:
        return finish('square', S)
    if S >= cap:
        raise ValueError('cap must exceed sqrt(n) on nonsquares')
    _, L, H, _ = layout(n, m, True, w, cap)
    B = 1+isqrt((2*cap-1)//H)
    w['setup_roots'] += 1
    w['setup_quotients'] += 1
    info.update(L=L, H=H, B=B)
    stride_primes, D = None, 1
    for u in prime_bases(first, last, w):
        g = gcd(u, n)
        w['base_gcds'] += 1
        if g > 1:
            history.append((u, None, None, D))
            return finish('base_gcd', g)
        powers = Ladder(u, n)
        v = powers.get(L)
        w['stride_powers'] += 1
        h = short_power(v, n, 2*H, w)
        if crosscheck:
            # Excluded from the selector and batch cost counters.
            assert h == next((i for i in range(1, 2*H+1) if pow(v, i, n) == 1), None)
        if h is None:
            w['base_squares'] += powers.squares
            w['base_products'] += powers.products
            history.append((u, None, None, D))
            r = batch(n, m, cap, u, threshold=B, crosscheck=crosscheck)
            assert r['route'] in ('order_gcd', 'exact', 'polynomial', 'refinement')
            return finish('batch_'+r['route'], delegated=r)
        if stride_primes is None:
            stride_primes = factor_known(L, 'stride', w)
        divs = stride_primes | factor_known(h, 'exponent', w)
        d, factor = strip(n, powers, L*h, divs, w)
        w['base_squares'] += powers.squares
        w['base_products'] += powers.products
        if factor is not None:
            history.append((u, h, None, D))
            return finish('strip_gcd', factor)
        D = D//gcd(D, d)*d
        w['lcm_gcds'] += 1
        w['lcm_divisions'] += 1
        w['lcm_products'] += 1
        history.append((u, h, d, D))
        if D < B:
            continue
        low, stride = 2*S+1, D*D
        start = low + (n+1-low) % stride
        w['sum_reductions'] += 1
        found = set()
        for T in range(start, 2*cap+1, stride):
            w['sum_candidates'] += 1
            exact(n, 1, 1, T, w, found)
            if found:
                info['sum'] = T
                assert w['sum_candidates'] <= H
                return finish('shared_sum', min(found))
        raise AssertionError('no sum for the promised pair')
    return finish('exhausted')


def verify_orders(r, p, q):
    """Use known factors only after the search to check exact local orders."""
    for u, h, d, D in r['history']:
        if d is None:
            continue
        for prime in (p, q):
            assert (prime-1) % D == 0
            assert next(i for i in range(1, r['L']*h+1) if pow(u, i, prime) == 1) == d


def controls():
    """Selected branch controls, separate from the 34-bit census."""
    # The last block can be incomplete. Tiny orders cause repeated baby keys.
    checked = 0
    for n in range(2, 36):
        for v in range(1, n):
            if gcd(v, n) != 1:
                continue
            for span in range(1, 21):
                got = short_power(v, n, span, Counter())
                assert got == next((i for i in range(1, span+1) if pow(v, i, n) == 1), None)
                checked += 1
    assert checked == 7660
    print('independent bounded-order comparisons', checked)

    # A deliberately loose cap on 31*211 and a shifted prime interval.
    # Neither candidate reaches the threshold alone. The lcm does.
    for u, order in ((19, 15), (23, 10)):
        single = search(6541, first=u, last=u, crosscheck=True)
        assert single['route'] == 'exhausted' and not single['factors']
        assert single['history'] == [(u, 5, order, order)] and order < single['B']
        verify_orders(single, 31, 211)
    joint = search(6541, first=19, last=23, crosscheck=True)
    assert joint['route'] == 'shared_sum' and joint['factors'] == [31, 211]
    assert joint['history'] == [(19, 5, 15, 15), (23, 5, 10, 30)]
    assert (joint['H'], joint['B'], joint['sum']) == (382, 27, 242)
    assert joint['selector']['sum_candidates'] == 1
    verify_orders(joint, 31, 211)
    print('two consecutive bases', joint)

    # A full-width product where the earlier base-2 method stops on order 24.
    # Retaining h=37 in the known multiple gives the actual order 888.
    n = 11645436241
    previous = batch(n, 7, 1 << 17, 2, crosscheck=True)
    assert (previous['route'], previous['h'], previous['d']) == ('retry', 37, 24)
    lifted = search(n, crosscheck=True)
    assert lifted['route'] == 'shared_sum' and lifted['factors'] == [92353, 126097]
    assert lifted['history'] == [(2, 37, 888, 888)]
    assert (lifted['H'], lifted['B'], lifted['sum']) == (30, 94, 218450)
    assert lifted['selector']['sum_candidates'] == 1
    verify_orders(lifted, 92353, 126097)
    print('stripping the complete multiple', lifted)

    # Prime scans from 2 sometimes need the next base before a proper gcd.
    split = search(1082401, crosscheck=True)
    assert split['route'] == 'strip_gcd' and split['factors'] == [601, 1801]
    assert split['history'] == [(2, 25, 25, 25), (3, 75, None, 25)]
    verify_orders(split, 601, 1801)
    print('two bases from 2', split)
    local = search(8719834801, first=5, last=5, crosscheck=True)
    assert local['route'] == 'batch_order_gcd' and local['factors'] == [86857, 100393]
    print('local gcd after a global miss', local)


def main():
    controls()
    witness = Counter()
    fixed = list(prime_bases(2, 3181, witness))
    assert len(fixed) == 450 and fixed[-1] == 3181
    print('fixed full-width prime list setup', dict(witness))
    routes, selector, delegated = Counter(), Counter(), Counter()
    for p, q in grid():
        r = search(p*q, crosscheck=True)
        assert r['factors'] == [p, q]
        verify_orders(r, p, q)
        routes[r['route']] += 1
        selector.update(r['selector'])
        peak = max(delegated['peak_operand_bytes'], r['batch']['peak_operand_bytes'])
        delegated.update(r['batch'])
        delegated['peak_operand_bytes'] = peak
    assert routes == {'square': 13, 'batch_exact': 58, 'batch_polynomial': 97}
    assert (selector['stride_powers'], selector['bsgs_products'], selector['bsgs_lookups'],
            selector['scalar_modular_products'], selector['total_gcds']) == (155, 2498, 1284, 4513, 1395)
    assert (delegated['scalar_modular_products'], delegated['packed_products'],
            delegated['total_gcds']) == (64063, 17239, 14105)
    print('168-product grid', dict(routes))
    print('selector', dict(selector))
    print('delegated', dict(delegated))
    print('combined scalar products, packed products and gcds',
          selector['scalar_modular_products'] + delegated['scalar_modular_products'],
          delegated['packed_products'], selector['total_gcds'] + delegated['total_gcds'])


if __name__ == '__main__':
    main()
