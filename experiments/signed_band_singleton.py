"""Small controlled comparisons for a singleton group in a signed word.

Public trials use only the product and promised common bit width.
The supplied primes independently validate the orientation and the census.
"""
from collections import Counter
from itertools import combinations
from math import isqrt

from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through


def _sums(digits):
    sums = [0]
    for digit in digits:
        sums += [old + digit for old in sums]
    return sums


def _measure(n, s, residues, window=False):
    candidates = roots = 0
    hits = set()
    for r in residues:
        t = n - s - r
        if not t:
            continue
        candidates += 1
        z = r + 2 * s
        if window:
            if s == 1 and not (4*n <= z*z and 2*z*z < 9*n):
                continue
            if s == -1 and 2*z*z >= n:
                continue
        d = r*r - 4*s*t
        if d < 0:
            continue
        roots += 1
        if isqrt(d) ** 2 == d:
            hits.add(r)
    return candidates, roots, hits


def _unit_trial(n, width):
    word = signed_digits(n)
    s = word[0][1]
    assert word[0][0] == 0 and s == (1 if n % 4 == 1 else -1)
    terms = [v << i for i,v in word[1:]]
    brute = _measure(n, s, _sums(terms))
    low = [v << i for i,v in word[1:] if i < width]
    if s == 1:
        forced = [v << i for i,v in word if i in (width, width + 1)]
        assert len(forced) <= 1
        restricted = (forced[0] + r for r in _sums(low)) if forced else ()
    else:
        restricted = _sums(low)
    narrowed = _measure(n, s, restricted, window=True)
    assert brute[2] == narrowed[2]
    return s, brute, narrowed


def _oracle(p, q, i, s, available):
    # This is a separate, factor-informed accuracy control.
    n = p*q
    residues = set()
    for u in range(i+1):
        for direction in (1, -1):
            a = direction * (1 << u)
            b = s // a
            assert a*b == s
            r = a*p+b*q-2*s
            if r in available and n-s-r:
                residues.add(r)
    return residues


def census():
    totals = Counter()
    best = None
    primes = primes_through(1023)
    for width in range(4,11):
        cohort = [p for p in primes if p.bit_length() == width]
        for p,q in combinations(cohort,2):
            n = p*q
            if n.bit_length() != 2*width:
                continue
            s, brute, narrowed = _unit_trial(n, width)
            word = signed_digits(n)
            available = set(_sums([v<<i for i,v in word[1:]]))
            assert brute[2] == _oracle(p,q,0,s,available)
            category = 'positive' if s > 0 else 'negative'
            totals[category + '_products'] += 1
            totals[category + '_brute_candidates'] += brute[0]
            totals[category + '_brute_roots'] += brute[1]
            totals[category + '_restricted_candidates'] += narrowed[0]
            totals[category + '_restricted_roots'] += narrowed[1]
            totals[category + '_hit_products'] += bool(brute[2])
            totals[category + '_witnesses'] += len(brute[2])
            fermat = (p + q) // 2 - isqrt(n)
            totals['fermat_midpoints_all'] += fermat
            if brute[2]:
                totals['fermat_midpoints_unit_hit_products'] += fermat
                totals['restricted_roots_unit_hit_products'] += narrowed[1]
                record = (fermat, n, p, q, s, brute[:2], narrowed[:2], sorted(brute[2]))
                if best is None or record > best:
                    best = record
            if width <= 8:
                for j,(i,z) in enumerate(word):
                    s_j = z << i
                    options = _sums([v<<k for idx,(k,v) in enumerate(word) if idx != j])
                    got = _measure(n, s_j, options)
                    assert got[2] == _oracle(p,q,i,s_j,set(options))
                    totals['all_position_controls'] += 1
                    totals['all_position_candidates'] += got[0]
                    totals['all_position_witnesses'] += len(got[2])
    return dict(sorted(totals.items())), best


if __name__ == '__main__':
    totals, example = census()
    print('All equal-width, full product-width prime pairs over the stated widths', totals)
    print('Highest Fermat cost among units-digit hits (midpoints, N, p, q, S, baseline, restricted, residuals)', example)
