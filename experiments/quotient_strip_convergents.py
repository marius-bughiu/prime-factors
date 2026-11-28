"""Which hidden convergents win Lehman's search, and what does a public gcd save?"""

import json
from collections import Counter
from itertools import combinations
from math import gcd, isqrt

from experiments.continued_square import convergents
from experiments.quotient_strip_lehman_support import (
    FIXTURE as SUPPORT_FIXTURE, first_split, verify_allocation,
)


FIXTURE = SUPPORT_FIXTURE.with_name('quotient-strip-convergents.json')


def compare(n, cap):
    """Both searches take only the product and the public upper bound on its larger factor."""
    r, hit, base = first_split(n, cap, 'width_gap', 'heap')
    limit, other, screened = first_split(n, cap, 'width_gap', 'heap', primitive_sum=True)
    if (r, hit) != (limit, other):
        raise ArithmeticError('The gcd screen changed the first split')
    cost = Counter(extra_gcds=screened.pop('sum_multiplier_gcds', 0),
                   roots_saved=screened.pop('sum_multiplier_rejections', 0))
    screened['discriminant_square_roots'] += cost['roots_saved']
    if base != screened:
        raise ArithmeticError('Search work changed outside the gcd and discriminant-root steps')
    return r, hit, base, cost


def check_row(n, p, q, r, k, z, d):
    """Classify a primitive proper square after its factors are available."""
    hit = dict(multiplier=k, label=z, root=d)
    a, b = verify_allocation(n, p, q, r, hit)
    digits = list(convergents(q, p))
    if digits[-1] != (q, p) or gcd(z, k) != 1:
        raise ArithmeticError('Unexpected final convergent or nonprimitive sum')
    position = digits.index((a, b)) if (a, b) in digits else -1
    strict = 2*b*d < p
    early = 16*k <= r
    quarter = 4*k+2 <= r
    conservative = 2*b*(r+1) < p
    if ((early and not conservative) or ((quarter or conservative) and not strict)
            or (strict and position < 0) or 2*b*d == p or d == 0):
        raise ArithmeticError('An exact window or Legendre implication failed')
    counts = Counter(public_sixteenth=int(early), public_quarter=int(quarter),
                     hidden_uniform_gap=int(conservative), hidden_legendre=int(strict),
                     hidden_convergent=int(position >= 0), hidden_denominator_one=int(b == 1),
                     hidden_list_entries=len(digits))
    return [a, b], position, len(digits), counts


def small_prime(n):
    return n >= 2 and all(n % divisor for divisor in range(2, isqrt(n)+1))


def summarize(groups):
    totals, positions = Counter(), Counter()
    maximum = 0
    for group in groups:
        totals.update(group['counts'])
        maximum = max(maximum, group['max_hidden_list_length'])
        positions.update(str(row[1]) for row in group['rows'])
    return dict(counts=totals, max_hidden_list_length=maximum, winning_index_counts=positions)


def group_result(records, expected_work):
    counts, work = Counter(), Counter()
    rows = []
    peak = 0
    maximum = 0
    for record in records:
        n = int(record['n'])
        cap = 2**((n.bit_length()+1)//2)-1
        r, hit, base, cost = compare(n, cap)
        p, q = hit['factors']
        first = [hit[key] for key in ('multiplier', 'label', 'root')]
        if (not (p*q == n and p < q <= min(2*p, cap) and small_prime(p) and small_prime(q))
                or [str(p), str(q)] != record['factors'] or first != record['first']):
            raise ArithmeticError('The first square or its prime factors differ from the published control')
        shared = [base[k] for k in ('multipliers', 'allowed_candidates', 'discriminant_square_roots')]
        if shared != record['columns']['width_gap']:
            raise ArithmeticError('Per-input baseline work differs from the published heap')
        pair, position, length, measures = check_row(n, p, q, r, *first)
        if pair != record['allocation'] or position < 0:
            raise ArithmeticError('The first allocation differs from the expected hidden convergent')
        saved, extra = cost['roots_saved'], cost['extra_gcds']
        before = base['discriminant_square_roots']
        counts.update(measures)
        counts.update(cost)
        counts.update(products=1, baseline_roots=before, screened_roots=before-saved,
                      fewer_roots=int(saved > 0), same_roots=int(saved == 0))
        maximum = max(maximum, length)
        peak = max(peak, base.pop('peak_heap_entries'))
        work.update(base)
        rows.append([str(n), position, length, extra, saved])
    work['peak_heap_entries'] = peak
    if work != expected_work:
        raise ArithmeticError('Baseline setup or search counters differ from the published heap')
    return dict(counts=counts, max_hidden_list_length=maximum, rows=rows)


def small_oracle():
    """Independently enumerate all balanced primitive allocations in exact integer windows."""
    primes = [p for p in range(17, 128) if small_prime(p)]
    counts = Counter()
    examples = {}
    for p, q in combinations(primes, 2):
        if q > 2*p:
            continue
        n = p*q
        r, hit, _, _ = compare(n, isqrt(2*n))
        first = [hit[key] for key in ('multiplier', 'label', 'root')]
        rows = []
        for b in range(1, isqrt(r)+1):
            for a in range(b, min(2*b, r//b)+1):
                k, z, d = a*b, a*p+b*q, abs(a*p-b*q)
                f = 8*k*(r+1)
                if gcd(a, b) != 1 or (z*f)**2 > 4*k*n*(f+1)**2:
                    continue
                pair, index, _, measures = check_row(n, p, q, r, k, z, d)
                rows.append([k, z, d])
                counts.update(primitive_rows=1, primitive_convergents=measures['hidden_convergent'],
                              primitive_legendre=measures['hidden_legendre'])
                if n == 493 and [k, z, d] == [6, 109, 7]:
                    if index >= 0 or first >= [k, z, d]:
                        raise ArithmeticError('Expected a later primitive nonconvergent')
                    examples['later_nonconvergent'] = dict(
                        n=str(n), factors=[str(p), str(q)], first=first, later=[k, z, d],
                        allocation=pair, hidden_convergents=[list(c) for c in convergents(q, p)])
        if min(rows) != first or hit['factors'] != [p, q]:
            raise ArithmeticError('Independent exhaustive first allocation disagrees with the searches')
        pair, index, _, measures = check_row(n, p, q, r, *first)
        if index < 0:
            raise ArithmeticError('Small first split is absent from the canonical convergents')
        counts.update(products=1, first_convergents=1, first_legendre=measures['hidden_legendre'])
        if n == 2257:
            if first != [6, 233, 11] or measures['hidden_legendre']:
                raise ArithmeticError('Expected a first convergent outside the sufficient inequality')
            examples['first_outside_legendre'] = dict(
                n=str(n), factors=[str(p), str(q)], r=r, first=first, allocation=pair,
                hidden_index=index, twice_b_times_d=2*pair[1]*first[2])
    if len(examples) != 2:
        raise ArithmeticError('A named small control was missing')
    return dict(counts=counts, examples=examples)


def study():
    source = json.loads(SUPPORT_FIXTURE.read_text())
    groups = {name: group_result(g['records'], g['totals']['heap_width_gap'])
              for name, g in source['groups'].items()}
    return dict(
        scope=('First verified split of the width-guarded ascending Lehman heap. Each search receives '
               'only N and its stated factor-width cap. The finite canonical convergents of q/p are '
               'computed after the factors are recovered.'),
        work=('After the modulo-24 sum and four odd-prime square filters, compute gcd(z,k) once for '
              'k>1. Skip the discriminant root for gcd>1. The first primitive split has coprime sum '
              'and multiplier when k<p. Shared setup, heap, modular, endpoint and signal costs agree '
              'on each input. Group totals match the original width-guarded heap. Independent prime '
              'checks, expected data, and hidden continued fractions are outside the search costs.'),
        sufficient_tests=dict(public_sixteenth='16*k <= r', public_quarter='4*k+2 <= r',
                              hidden_uniform_gap='2*b*(r+1) < p', hidden_legendre='2*b*d < p'),
        row_columns=['N', 'hidden convergent index from zero', 'hidden list length including exact q/p',
                     'extra gcds', 'discriminant roots saved'],
        holdout=summarize(group for name, group in groups.items() if name.endswith('_bit_holdout')),
        all_published=summarize(groups.values()), groups=groups, small_oracle=small_oracle())


if __name__=='__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Hidden convergents or primitive-sum gcd comparison differs from the fixture')
    print('Verified hidden convergents and matched first Lehman splits on 98 published products.')
