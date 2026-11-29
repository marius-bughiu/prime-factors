"""Replay exact norm scans and balanced prime trial division on odd semiprimes."""

import argparse
import json
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path

from experiments.gap_coverage import primes_through


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'two-norm-sum-readings.json'
METHODS = {3: ('negative_a', 'negative_y', 'negative_mod3', 'negative_two_charts'),
           7: ('positive_two_charts', 'positive_even_y')}
CONTROLS = ((41, 59), (47, 61), (607, 937), (883, 941))


def progression(lo, hi, r, step):
    """Return the integers in [lo,hi] having residue r."""
    return range(lo + (r-lo) % step, hi + 1, step)


def schedule(n, method):
    if method not in METHODS.get(n % 8, ()):
        raise ValueError('The method must match a product three or seven modulo eight')
    if method == 'negative_two_charts':
        h, last_a, last_y = isqrt(n//3), isqrt(n), isqrt(n//2)
        r = 1 if n%16 == 3 else 3
        groups = [('a', progression(h+1, last_a, z, 8)[::-1]) for z in (r, 8-r)]
        groups.append(('y', progression(h+1, last_y, 1, 2)))
        return groups, 3, h
    if method == 'negative_y' or (method == 'negative_mod3' and n%3 == 1):
        mod3 = method == 'negative_mod3'
        return [('y', range(3 if mod3 else 1, isqrt(n//2)+1, 6 if mod3 else 2))], 1, None
    if method in ('negative_a', 'negative_mod3'):
        r = 1 if n%16 == 3 else 3
        last = isqrt(n)
        groups = []
        for residue in (r, 8-r):
            step = 8
            if method == 'negative_mod3' and n%3 == 2:
                # Choose the unique member of this mod-eight class divisible by three.
                residue += 8 * ((-2*residue) % 3)
                step = 24
            groups.append(('a', progression(1, last, residue, step)[::-1]))
        return groups, 1, None
    low = isqrt(n//2)
    r = isqrt(n)
    if method == 'positive_even_y':
        return [('y', progression(low+1, r, 0, 2))], 2, None
    shared = isqrt(36*n//7)
    groups = [('y', progression(low+1, shared//3, 0, 2))]
    top = shared//2
    shift = 3 if n%16 == 7 else 1
    for residue in (shift, 8-shift):
        groups.append(('u', progression(r+1, top, residue, 8)))
    return groups, 3, None


def scan(n, method):
    groups, setup, h = schedule(n, method)
    scheduled = sum(len(indices) for _, indices in groups)
    checked = 0
    first = None
    hit_charts = set()
    center_checks = int(h is not None)
    if h is not None and n == 3*h*h:
        first = dict(chart='equal', coordinate=h, other=h, ordinal=0)
        hit_charts.add('equal')
    for chart, indices in groups:
        for i in indices:
            if chart == 'a':
                target = (n-i*i)//2
            elif chart == 'u':
                target = (i*i-n)//2
            elif n%8 == 3:
                target = n-2*i*i
            else:
                target = 2*i*i-n
            root = isqrt(target)
            checked += 1
            if root*root == target:
                hit_charts.add(chart)
                if first is None:
                    first = dict(chart=chart, coordinate=i, other=root, ordinal=checked)
    return dict(setup_roots=setup, center_equality_checks=center_checks, scheduled_candidate_roots=scheduled,
                early_candidate_roots=first['ordinal'] if first else scheduled,
                first=first, chart_hits=sorted(hit_charts))


def balanced_trial(n, width, primes):
    """Use the public factor width and product, scanning only eligible primes."""
    factor_max = (1 << width)-1
    low = max(1 << (width-1), (n+factor_max-1)//factor_max)
    start = bisect_left(primes, low)
    stop = bisect_right(primes, isqrt(n))
    for pos in range(start, stop):
        p = primes[pos]
        if n%p == 0:
            return (p, n//p), stop-start, pos-start+1
    raise ArithmeticError('No factor in the promised balanced trial interval')


def oracle(primes):
    local = {}
    for p in primes:
        squares = {r*r % p for r in range((p+1)//2)}
        local[p] = {-2: (-2) % p in squares, 2: 2 % p in squares}
    return local


def inspect(p, q, primes, local):
    n = p*q
    radicand = -2 if n%8 == 3 else 2
    expected = local[p][radicand] and local[q][radicand]
    scans = {method: scan(n, method) for method in METHODS[n%8]}
    for method, row in scans.items():
        decision = row['first'] is not None
        if decision != expected or (n+(1 if decision else 9))%16 != (p+q)%16:
            raise ArithmeticError(f'{method} failed the modular or factor-sum check at {n}')
    factors, scheduled, early = balanced_trial(n, (n.bit_length()+1)//2, primes)
    if factors != (p, q):
        raise ArithmeticError('Balanced trial disagrees with the validation labels')
    return dict(product=str(n), expected_prime_factors=[str(p), str(q)], radicand=radicand,
                modular_square=expected, factor_sum=p+q, sum_mod16=(p+q)%16, scans=scans,
                trial_scheduled_prime_remainders=scheduled, trial_early_prime_remainders=early)


def summarize(branch, cases):
    methods = METHODS[branch]
    summaries = []
    for flag in (False, True):
        selected = [case for case in cases if case['modular_square'] == flag]
        roots = {method: {key: sum(case['scans'][method][key] for case in selected)
                          for key in ('setup_roots', 'center_equality_checks', 'scheduled_candidate_roots', 'early_candidate_roots')}
                 for method in methods}
        item = dict(answer=flag, cases=len(selected), roots=roots,
                    trial_scheduled_prime_remainders=sum(c['trial_scheduled_prime_remainders'] for c in selected),
                    trial_early_prime_remainders=sum(c['trial_early_prime_remainders'] for c in selected))
        if branch == 3 and flag:
            coverage = Counter(tuple(c['scans']['negative_two_charts']['chart_hits']) for c in selected)
            item['negative_chart_coverage'] = dict(high_a_only=coverage['a',], high_y_only=coverage['y',],
                                                   both=coverage['a','y'], equal=coverage['equal',])
        if branch == 7 and flag:
            coverage = Counter(tuple(c['scans']['positive_two_charts']['chart_hits']) for c in selected)
            item['positive_chart_coverage'] = dict(even_y_only=coverage['y',], odd_u_only=coverage['u',],
                                                   both=coverage['u','y'])
        summaries.append(item)
    return dict(product_mod8=branch, cases=len(cases), by_answer=summaries)


def study():
    primes = primes_through(1023)
    bands = {width: [p for p in primes if p.bit_length() == width] for width in (9, 10)}
    validation_primes = sorted(set(bands[9]+bands[10]).union(p for pair in CONTROLS for p in pair))
    local = oracle(validation_primes)
    populations = []
    for width, band in bands.items():
        full = [(p,q) for p,q in combinations(band, 2) if (p*q).bit_length() == 2*width]
        excluded = Counter(p*q%8 for p,q in full)
        reports = [inspect(p, q, primes, local) for p,q in full if p*q%8 in METHODS]
        populations.append(dict(prime_bits=width, product_bits=2*width, distinct_primes=len(band),
            pairs_before_width_filter=len(band)*(len(band)-1)//2, full_width_products=len(full),
            outside_families={'one_mod8': excluded[1], 'five_mod8': excluded[5]},
            families=[summarize(k, [c for c in reports if int(c['product'])%8 == k]) for k in METHODS]))
    return dict(
        selection='All sorted distinct 9- and 10-bit prime pairs giving a full-width product. '
                  'Only 3 and 7 modulo 8 have scans here. The 12-bit and 20-bit matched controls '
                  'were chosen independently of the aggregate comparison.',
        order='Negative a: descend in the first mod-eight lane (1 or 3), then descend in its negative. '
              'Negative y: increase through positive odd values. The mod-three version uses y=3 mod6 '
              'for N=1 mod3 and a=0 mod3 for N=2 mod3; it uses both original a lanes for N=0 mod3. '
              'The negative two-chart variant checks N=3H², H=isqrt(N//3), then descends in the two '
              'a lanes above H and ascends in odd y above H. Positive: ascend in even y first, then ascend in the smaller allowed u mod-eight class, '
              'then in its negative. The two upper endpoints share isqrt((36*N)//7), divided by '
              'three for y and two for u. The single-chart baseline uses the full even-y window.',
        costs='The replay exhausts each complete schedule to check both chart families. Early cost is '
              'the first witness ordinal, or the complete count on a miss. All range setup roots are '
              'charged up front on every case. Each candidate charges one integer square root. Trial '
              'division uses the shared prime sieve, one isqrt and one ceiling division per case, two '
              'binary searches, one remainder per eligible prime until its first factor, and one final '
              'quotient to recover its cofactor. Modular-square checks use factor labels only for '
              'validation. Root and remainder counts are separate units.',
        shared_setup=dict(prime_sieve_limit=1023, prime_sieve_flag_bytes=1024,
                          prime_sieve_mark_writes=sum((1023-p*p)//p+1 for p in primes if p*p<=1023),
                          validation_primes=len(validation_primes),
                          validation_modular_squares=sum((p+1)//2 for p in validation_primes)),
        census=populations, controls=[inspect(p, q, primes, local) for p, q in CONTROLS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('The two-norm sum reading receipt differs')
        print('Verified both norm decisions, their scan costs and factor sums.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
