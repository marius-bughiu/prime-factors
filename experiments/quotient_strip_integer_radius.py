"""Compare one and two Lehman window endpoints through the first factorization."""

import argparse
import json
import platform
from collections import Counter
from functools import partial
from math import isqrt
from statistics import median
from time import process_time_ns

from experiments.quotient_strip_gap_roots import GapReader
from experiments.quotient_strip_global_squares import lehman_first
from experiments.quotient_strip_lehman_support import (
    FIXTURE as SUPPORT_FIXTURE, first_split, integer_radius_levels,
)


FIXTURE = SUPPORT_FIXTURE.with_name('quotient-strip-integer-radius.json')
METHODS = ('two_raw', 'one_raw', 'two_lifted', 'one_lifted')


def search(n, cap, method):
    reader = partial(GapReader, 'lifted_crt') if method.endswith('_lifted') else None
    return first_split(n, cap, 'width_gap', 'heap', primitive_sum=True, root_reader=reader,
                       one_endpoint=method.startswith('one_'))


def add_work(total, work):
    peak = max(total['peak_heap_entries'], work['peak_heap_entries'])
    total.update(work)
    total['peak_heap_entries'] = peak


def pack(methods):
    """Record shared counters once; all remaining entries are exclusive to each method."""
    keys = set().union(*methods.values())
    common = {key:methods[METHODS[0]][key] for key in sorted(keys)
              if len({work[key] for work in methods.values()}) == 1}
    specific = {name:{key:value for key,value in work.items() if key not in common}
                for name,work in methods.items()}
    return dict(shared=common, methods=specific)


def compare(records):
    totals = {method:Counter() for method in METHODS}
    rows = []
    for row in records:
        n = int(row['n'])
        cap = 2**((n.bit_length()+1)//2)-1
        runs = {method:search(n, cap, method) for method in METHODS}
        r, hit, baseline = runs['two_raw']
        first = [hit[key] for key in ('multiplier', 'label', 'root')]
        if first != row['first'] or list(map(str, hit['factors'])) != row['factors']:
            raise ArithmeticError('The original first split differs from the published control')
        for method, (limit, found, work) in runs.items():
            if (limit, found) != (r, hit) or work['multipliers'] != baseline['multipliers']:
                raise ArithmeticError(f'{method} changed the first split or heap position for {n}')
            if method.startswith('two_'):
                # These multiplications are explicit in the original upper endpoint and label loop.
                work['upper_denominator_products'] = work['multipliers']
                work['upper_endpoint_squares'] = work['multipliers']
                work['upper_radicand_products'] = work['multipliers']
                work['empty_column_comparisons'] = work['multipliers']
                work['gap_square_products'] = work['allowed_candidates']
            else:
                work['gap_square_products'] = work['gap_bound_comparisons']
                expected = work['allowed_candidates']+work['multipliers']-1
                if work['gap_bound_comparisons'] != expected:
                    raise ArithmeticError('Missing or repeated terminal radius comparison')
            add_work(totals[method], work)
        new = runs['one_raw'][2]
        if (new['allowed_candidates'] > baseline['allowed_candidates']
                or new['endpoint_square_roots']*2 != baseline['endpoint_square_roots']):
            raise ArithmeticError('One endpoint increased the candidate set or missed a column')
        rows.append([str(n), *first, new['multipliers'], baseline['allowed_candidates'], new['allowed_candidates'],
                     *[work['discriminant_square_roots'] for _,_,work in runs.values()]])
    return totals, rows


def oracle():
    """Check complete unfiltered label windows against the exact classical upper endpoint."""
    counts, examples = Counter(), {}
    r = 1
    for n in range(8, 8193):
        if n == (r+1)**3:
            r += 1
        s = r+1
        lower, upper, cutoff = integer_radius_levels(n, r)
        category = 'zero' if cutoff == 0 else 'beyond_last' if cutoff > r else 'inside'
        counts[f'cutoff_{category}'] += 1
        examples.setdefault(category, dict(n=n, r=r, cutoff=cutoff, squared_radii=[lower,upper]))
        for k in range(1, r+1):
            bound = upper if k <= cutoff else lower
            gap_budget = n*(16*k*s+1)//(16*k*s*s)
            if isqrt(gap_budget)**2 != bound:
                raise ArithmeticError('Squared integer radius differs from the exact gap budget')
            rad = 4*k*n
            f = 8*k*s
            start = isqrt(rad-1)+1
            old_end = isqrt(rad*(f+1)**2)//f
            z = start
            while z*z-rad <= bound:
                z += 1
            if z-1 > old_end:
                raise ArithmeticError('The integer-radius interval exceeds the classical window')
            counts['columns'] += 1
            counts['fringe_nonsquares'] += old_end-z+1
            for label in range(start, old_end+1):
                disc = label*label-rad
                if isqrt(disc)**2 == disc:
                    if label >= z:
                        raise ArithmeticError('The radius discarded an integral square')
                    counts['integral_square_labels'] += 1
            # Exhibit an actual square exactly at the larger radius and on each side of the switch.
            if 0 < cutoff < r and k in (cutoff, cutoff+1):
                label = isqrt(rad+upper)
                if label*label == rad+upper:
                    allowed = k == cutoff
                    if (start <= label <= old_end) != allowed:
                        raise ArithmeticError('Unexpected upper-radius square at the cutoff')
                    kind = 'square_at_cutoff' if allowed else 'square_after_cutoff'
                    examples.setdefault(kind, dict(n=n, r=r, cutoff=cutoff, k=k,
                                                  label=label, gap=isqrt(upper), admitted=allowed))
    if len(examples) != 5:
        raise ArithmeticError('The bounded oracle missed a cutoff regime or boundary')
    return dict(n_inclusive=[8,8192], counts=counts, examples=examples)


def study():
    data = json.loads(SUPPORT_FIXTURE.read_text())['groups']
    groups = {}
    holdout = {method:Counter() for method in METHODS}
    combined = {method:Counter() for method in METHODS}
    for name, group in data.items():
        totals, rows = compare(group['records'])
        groups[name] = dict(products=len(rows), work=pack(totals), rows=rows)
        for method,work in totals.items():
            add_work(combined[method], work)
            if name.endswith('_bit_holdout'):
                add_work(holdout[method], work)
    return dict(
        scope=('The same width-guarded Lehman heap with the primitive sum test runs through its first '
               'verified split. Only N and the public factor-width bound enter a search. The original '
               'two-endpoint window and the squared integer radius each use either an ordinary '
               'discriminant square root or the lifted CRT reader.'),
        costs=('The one-endpoint loop computes z*z directly on each bound comparison, including '
               'the first inadmissible label after each completed column. Setup counts variable-size '
               'products, squares and the cutoff division per product. The two-endpoint comparison '
               'includes the denominator product, upper-endpoint square, and radicand product at '
               'every multiplier. Comparisons, roots and divisions are separate operation counts.'),
        row_columns=['N','first k','first z','first gap','multipliers',
                     'two-endpoint labels','one-endpoint labels',*[m+' discriminant roots' for m in METHODS]],
        groups=groups, holdout_work=pack(holdout), all_published_work=pack(combined), oracle=oracle(),
        upper_radius_first_hit=upper_radius_first_hit())


def upper_radius_first_hit():
    """A separate constructed semiprime whose winning square needs the larger radius."""
    n, cap = 96696851, 16383
    r, reference, _ = lehman_first(n, 'sum_mod24_four_primes')
    first = [reference[key] for key in ('multiplier', 'label', 'root')]
    lower, upper, cutoff = integer_radius_levels(n, r)
    k, z, d = first
    if (reference['factors'] != [7069, 13679] or first != [2, 27817, 459] or r != 458
            or k != cutoff or not lower < d*d == upper or z*z-d*d != 4*k*n):
        raise ArithmeticError('Constructed upper-radius control missed its cutoff square')
    endpoints = {}
    for method in METHODS:
        limit, hit, work = search(n, cap, method)
        if (limit, hit) != (r, reference):
            raise ArithmeticError(f'{method} changed the cutoff-square first hit')
        endpoints[method] = work['endpoint_square_roots']
    return dict(n=str(n), factors=list(map(str, reference['factors'])), public_partner_cap=cap,
                r=r, cutoff=cutoff, squared_radii=[lower, upper], first=first, endpoint_square_roots=endpoints)


def timings(repeats):
    groups = json.loads(SUPPORT_FIXTURE.read_text())['groups']
    products = [int(row['n']) for name,g in groups.items() if name.endswith('_bit_holdout')
                for row in g['records']]
    samples = {method:[] for method in METHODS}
    for i in range(repeats):
        offset = i % len(METHODS)
        for method in METHODS[offset:]+METHODS[:offset]:
            start = process_time_ns()
            for n in products:
                search(n, 2**((n.bit_length()+1)//2)-1, method)
            samples[method].append((process_time_ns()-start)/1e6)
    print(json.dumps(dict(python=platform.python_version(), system=platform.system(), machine=platform.machine(),
                          inputs=len(products), repetitions=repeats,
                          median_cpu_ms={m:median(v) for m,v in samples.items()}), indent=2))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timings', type=int, metavar='REPEATS')
    args = parser.parse_args()
    if args.timings is not None:
        if args.timings < 1:
            parser.error('REPEATS must be positive')
        timings(args.timings)
    elif study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Integer-radius first splits, counters or complete windows differ from the fixture')
    else:
        print('Verified all 98 first splits and the complete integer windows for N from 8 through 8192.')
