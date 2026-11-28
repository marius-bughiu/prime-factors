"""Read or exclude a Lehman discriminant root using a primitive allocation's signed residue."""

import argparse
import json
import platform
from collections import Counter
from functools import partial
from math import gcd, isqrt
from statistics import median
from time import process_time_ns

from experiments.quotient_strip_lehman_support import (
    FIXTURE as SUPPORT_FIXTURE, first_split, heap_columns, public_gap,
)


FIXTURE = SUPPORT_FIXTURE.with_name('quotient-strip-gap-roots.json')
METHODS = ('raw', 'farey_parent', 'crt', 'lifted_crt')


def ordinary_root(disc, work):
    work['discriminant_square_roots'] += 1
    root = isqrt(disc)
    return root if root*root == disc else None


class GapReader:
    """Prepare a column only after the public modular and coprimality tests pass."""

    def __init__(self, mode, product, k, pairs, work):
        self.mode, self.k, self.work = mode, k, work
        self.pairs = list(pairs)
        self.coefficients = {}
        self.modulus = 2*k
        work['reader_columns'] += 1
        work['grouped_allocations'] += len(self.pairs)
        if mode == 'lifted_crt' and k > 1:
            self.modulus = 2*(k*k)
            self.twice_product = 2*product
            work['setup_squares'] += 1

    def coefficient(self, a, b):
        pair = (a, b)
        if pair in self.coefficients:
            return self.coefficients[pair]
        work = self.work
        # For b=1, E=0 satisfies both CRT conditions. Otherwise E=A*(A^-1 mod B).
        t = -1
        if b > 1:
            if self.mode == 'lifted_crt':
                a, b = a*a, b*b
                work['setup_squares'] += 2
            t = 2*(a*pow(a, -1, b))-1
            work['allocation_inverses'] += 1
            work['setup_products'] += 1
        if self.mode == 'farey_parent':
            t = (2*self.k + min(t, 2*self.k-t))**2
            work['setup_squares'] += 1
        self.coefficients[pair] = t
        return t

    def __call__(self, z, disc):
        work = self.work
        work['reader_labels'] += 1
        if self.k == 1:
            work['unit_column_labels'] += 1
            root = ordinary_root(disc, work)
            if root is not None:
                work['unit_column_square_hits'] += 1
            return root
        if self.mode == 'farey_parent':
            square = z*z
            work['parent_label_squares'] += 1
            for a, b in self.pairs:
                if b == 1:
                    return ordinary_root(disc, work)
                work['parent_products'] += 1
                if disc*self.coefficient(a, b) < square:
                    return ordinary_root(disc, work)
            work['parent_rejections'] += 1
            return None

        signed_sum = z
        if self.mode == 'lifted_crt':
            # If XY=kN and X+Y=z, the signed gap modulo 2k² uses z−2kN/z.
            signed_sum -= self.twice_product*pow(z, -1, self.k)
            work['label_inverses'] += 1
            work['label_products'] += 1
        unresolved = False
        for a, b in self.pairs:
            residue = self.coefficient(a, b)*signed_sum % self.modulus
            work['residue_products'] += 1
            work['residue_remainders'] += 1
            m = min(residue, self.modulus-residue)
            first_square = m*m
            work['residue_squares'] += 1
            if first_square == disc:
                work['first_residue_hits'] += 1
                return m
            if first_square > disc:
                continue
            # If the two signs coincide, the next distinct magnitude is M+m.
            second = self.modulus-m if 2*m != self.modulus else self.modulus+m
            second_square = second*second
            work['residue_squares'] += 1
            if second_square == disc:
                work['second_residue_hits'] += 1
                return second
            if second_square < disc:
                unresolved = True
        if unresolved:
            work['unresolved_labels'] += 1
            root = ordinary_root(disc, work)
            if root is not None:
                work['unresolved_square_hits'] += 1
            return root
        work['residue_rejections'] += 1
        return None


def search(n, cap, mode):
    if mode not in METHODS:
        raise ValueError('Unknown primitive-gap reader')
    reader = None if mode == 'raw' else partial(GapReader, mode)
    return first_split(n, cap, 'width_gap', 'heap', primitive_sum=True, root_reader=reader)


def parent_coverage(n, cap, r, expected):
    """Count automatic parent inequalities in a separate replay of the raw first-hit scan."""
    counts = Counter(actual_rejections=0)
    width = r+1

    def prepare(product, k, pairs, work):
        pairs = list(pairs)
        universal = 9*k < 4*width
        unit = any(b == 1 for _, b in pairs)
        if not unit:
            reader = GapReader('farey_parent', product, k, pairs, work)
            coefficient_sq = min(reader.coefficient(a, b) for a, b in pairs)
            automatic = coefficient_sq*(16*k*width+1) < 64*(k*width)**2
            if universal and not automatic:
                raise ArithmeticError('Universal prefix failed its coefficient inequality')

        def read(z, disc):
            counts['labels_in_universal_prefix'] += int(universal)
            if unit:
                counts['denominator_one'] += 1
            else:
                counts['coefficient_automatic' if automatic else 'requires_actual_test'] += 1
                if coefficient_sq*disc >= z*z:
                    if automatic:
                        raise ArithmeticError('Automatic parent inequality failed on an admitted label')
                    counts['actual_rejections'] += 1
            return ordinary_root(disc, work)
        return read

    _, hit, _ = first_split(n, cap, 'width_gap', 'heap', primitive_sum=True, root_reader=prepare)
    if hit != expected:
        raise ArithmeticError('Diagnostic replay changed the first proper split')
    counts['products_ending_in_universal_prefix'] = int(9*hit['multiplier'] < 4*width)
    return counts


def compare(records):
    costs = {mode:Counter() for mode in METHODS}
    shared = Counter()
    diagnostic = Counter()
    rows = []
    for record in records:
        n = int(record['n'])
        cap = 2**((n.bit_length()+1)//2)-1
        r, first, base = search(n, cap, 'raw')
        if ([first[key] for key in ('multiplier', 'label', 'root')] != record['first']
                or list(map(str, first['factors'])) != record['factors']):
            raise ArithmeticError('Raw search changed the published first split')
        roots = base.pop('discriminant_square_roots')
        costs['raw']['discriminant_square_roots'] += roots
        coverage = parent_coverage(n, cap, r, first)
        categories = ('denominator_one', 'coefficient_automatic', 'requires_actual_test')
        if sum(coverage[key] for key in categories) != roots:
            raise ArithmeticError('The parent diagnostic missed a root candidate')
        diagnostic.update(coverage)
        root_calls = [str(n), roots]
        for mode in METHODS[1:]:
            limit, hit, work = search(n, cap, mode)
            if (limit, hit) != (r, first):
                raise ArithmeticError(f'{mode} changed the first split for {n}')
            for key, value in base.items():
                if work.pop(key, 0) != value:
                    raise ArithmeticError(f'{mode} changed {key} for {n}')
            if work['reader_labels'] != roots:
                raise ArithmeticError('Root reader received a different set of candidates')
            root_calls.append(work['discriminant_square_roots'])
            if mode != 'farey_parent':
                dispositions = ('first_residue_hits', 'second_residue_hits', 'unresolved_labels',
                                'residue_rejections', 'unit_column_labels')
                if sum(work[key] for key in dispositions) != roots:
                    raise ArithmeticError('A CRT candidate lacks a disposition')
            costs[mode].update(work)
        peak = max(shared['peak_heap_entries'], base.pop('peak_heap_entries'))
        shared.update(base)
        shared['peak_heap_entries'] = peak
        rows.append(root_calls)
    return dict(products=len(records), shared=shared, costs=costs, parent_coverage=diagnostic, rows=rows)


def combine(groups):
    result = dict(products=0, shared=Counter(), costs={mode:Counter() for mode in METHODS},
                  parent_coverage=Counter())
    for group in groups:
        result['products'] += group['products']
        result['parent_coverage'].update(group['parent_coverage'])
        peak = max(result['shared']['peak_heap_entries'], group['shared']['peak_heap_entries'])
        result['shared'].update(group['shared'])
        result['shared']['peak_heap_entries'] = peak
        for mode in METHODS:
            result['costs'][mode].update(group['costs'][mode])
    return result


def oracle():
    """Check both signed congruences on independent integer products, including composites."""
    counts = Counter()
    for b in range(1, 8):
        for a in range(b, 2*b+1):
            k = a*b
            if k == 1 or gcd(a, b) != 1:
                continue
            for p in range(3, 32, 2):
                for q in range(3, 48, 2):
                    n, z, signed = p*q, a*p+b*q, a*p-b*q
                    if gcd(z, k) != 1:
                        continue
                    square = signed*signed
                    counts['products_and_allocations'] += 1
                    counts['negative_signed_gaps' if signed < 0 else 'nonnegative_signed_gaps'] += 1
                    for mode, degree in (('crt', 1), ('lifted_crt', 2)):
                        work = Counter()
                        reader = GapReader(mode, k*n, k, [(a, b)], work)
                        # Independent brute CRT representative, without inverses.
                        e = next(value for value in range(0, k**degree, a**degree)
                                 if (value-1) % b**degree == 0)
                        base = z if degree == 1 else z-2*k*n*next(
                            u for u in range(k) if u*z % k == 1)
                        if (signed-(2*e-1)*base) % (2*k**degree):
                            raise ArithmeticError('Signed residue disagrees with the actual allocation')
                        if reader(z, square) != abs(signed):
                            raise ArithmeticError('CRT reader missed a true signed gap')
                        # Consecutive integers above a positive square cannot also be square.
                        if square and reader(z, square+1) is not None:
                            raise ArithmeticError('CRT reader accepted a nonsquare')
                        for key in ('first_residue_hits', 'second_residue_hits', 'unresolved_labels'):
                            counts[f'{mode}_{key}'] += work[key]

    if not all(counts[f'{mode}_{key}'] for mode in ('crt', 'lifted_crt')
               for key in ('first_residue_hits', 'second_residue_hits', 'unresolved_labels')):
        raise ArithmeticError('Small controls missed a residue or fallback branch')
    return counts


def repeated_multiplier():
    # Constructed with 28p−15q=1. The first allocation in actual heap order fails.
    n, cap = 76386577, 16383
    r, first, _ = search(n, cap, 'raw')
    k, z, d = (first[key] for key in ('multiplier', 'label', 'root'))
    if [k, z, d] != [420, 358231, 1] or first['factors'] != [6397, 11941]:
        raise ArithmeticError('Constructed control lost its first split')
    gap = public_gap(n, r, cap, 'width_gap', Counter())
    group = next(rows for product, rows in heap_columns(r, gap, Counter(), grouped=True) if product == k)
    pairs = [(a, b) for _, a, b, _ in group]
    if pairs != [(21, 20), (28, 15)]:
        raise ArithmeticError('Repeated multiplier changed heap order')
    for mode in ('crt', 'lifted_crt'):
        wrong = GapReader(mode, k*n, k, pairs[:1], Counter())
        if wrong(z, d*d) is not None or search(n, cap, mode)[1] != first:
            raise ArithmeticError('The second allocation must supply the first split')
    return dict(n=str(n), factors=list(map(str, first['factors'])), cap=cap, r=r, first=[k, z, d],
                heap_allocations=[list(pair) for pair in pairs], winning_allocation=list(pairs[1]))


def study():
    data = json.loads(SUPPORT_FIXTURE.read_text())['groups']
    groups = {name:compare(group['records']) for name, group in data.items()}
    return dict(
        scope=('First verified split from the same public width-guarded Lehman heap after the '
               'sum/multiplier gcd. Each reader sees all eligible coprime allocations of each '
               'multiplier. The stored factors and expected square are checked after each search.'),
        work=('Shared counters include endpoint roots and signal gcds. Reader costs count allocation '
              'and label inverses, variable-size products, squares and explicit residue remainders. '
              'Each discriminant_square_roots call also checks its result with one multiplication. '
              'Doubling, comparisons, heap tuple access and operations internal to a modular inverse '
              'are outside the product counts. Each column caches allocation coefficients after first '
              'use. Timings measure complete instrumented searches.'),
        root_call_columns=['N', *METHODS],
        parent_diagnostic=('Separate replay outside search costs and timings. With w=r+1 and C the '
                           'smallest eligible parent coefficient, C²(16kw+1)<64k²w² certifies a '
                           'parent pass independently of z. The universal prefix 9k<4w overlaps '
                           'the three disjoint label categories.'),
        groups=groups, holdout=combine(g for name, g in groups.items() if name.endswith('_bit_holdout')),
        all_published=combine(groups.values()), signed_oracle=oracle(),
        constructed_repeated_multiplier=repeated_multiplier())


def timings(repeats):
    products = [int(row['n']) for name, g in json.loads(SUPPORT_FIXTURE.read_text())['groups'].items()
                if name.endswith('_bit_holdout') for row in g['records']]
    samples = {mode:[] for mode in METHODS}
    for i in range(repeats):
        for mode in METHODS[i%len(METHODS):]+METHODS[:i%len(METHODS)]:
            start = process_time_ns()
            for n in products:
                search(n, 2**((n.bit_length()+1)//2)-1, mode)
            samples[mode].append((process_time_ns()-start)/1e6)
    print(json.dumps(dict(python=platform.python_version(), machine=platform.machine(),
          system=platform.system(), repetitions=repeats, inputs=len(products),
          median_cpu_ms={mode:median(values) for mode, values in samples.items()}), indent=2))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timings', type=int, metavar='REPEATS')
    args = parser.parse_args()
    if args.timings is not None:
        if args.timings < 1:
            parser.error('REPEATS must be positive')
        timings(args.timings)
    elif study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Primitive gap-root comparison differs from its fixture')
    else:
        print('Verified both CRT gap readers and matched all 98 first splits.')
