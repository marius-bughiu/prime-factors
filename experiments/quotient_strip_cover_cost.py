"""Charge every bin in a complete public ratio cover, then count distinct weighted labels."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt
from typing import NamedTuple

from experiments.quotient_strip_neighbor_certificate import FIXTURE as COHORT, factor_range, trace_range
from experiments.quotient_strip_weight_records import record_menu


FIXTURE = COHORT.with_name('quotient-strip-cover-cost.json')
DEPTHS = (0, 2, 4, 6, 8, 10)


class Trace(NamedTuple):
    a: int
    b: int
    first: int
    last: int

    def count(self):
        return max(0, self.last - self.first + 1)


def scan(n, depth):
    """Choose both schedules using only the product, bin endpoints and public cap."""
    size = 1 << depth
    cap = isqrt(4 * size)
    schedules = {'unit_sum': [], 'record_menu': []}
    work = {policy: Counter() for policy in schedules}
    for j in range(size):
        low = Fraction(size + j, size)
        high = Fraction(size + j + 1, size)
        xl, xh = factor_range(n, low, high)
        for counters in work.values():
            counters['factor_endpoint_roots'] += 2
            counters['factor_endpoint_divisions'] += 2
        if xl > xh:
            for policy, schedule in schedules.items():
                schedule.append(None)
                work[policy]['empty_coordinate_bins'] += 1
            continue
        # Evaluate the common (1,1) row once, but charge it to each standalone policy.
        unit_work = Counter()
        unit = Trace(1, 1, *trace_range(n, 1, 1, xl, xh, unit_work, 'trace'))
        schedules['unit_sum'].append(unit)
        for counters in work.values():
            counters.update(unit_work)
        theta = Fraction(n, xl * xh)
        menu = record_menu(theta * theta, cap)
        counters = work['record_menu']
        counters['menus_built'] += 1
        best = unit
        for a, b in menu:
            if (a, b) == (1, 1):
                continue
            row = Trace(a, b, *trace_range(n, a, b, xl, xh, counters, 'trace'))
            if row.count() < best.count():
                best = row
        schedules['record_menu'].append(best)
    return schedules, work


def distinct_count(rows):
    """Count the union of integer intervals separately for each primitive weight pair."""
    intervals = defaultdict(list)
    for row in rows:
        if row is not None and row.first <= row.last:
            intervals[row.a, row.b].append((row.first, row.last))
    total = 0
    for ranges in intervals.values():
        covered = None
        for lo, hi in sorted(ranges):
            start = lo if covered is None else max(lo, covered + 1)
            total += max(0, hi - start + 1)
            covered = hi if covered is None else max(covered, hi)
    return total


def verify(n, expected, rows):
    """Check the true ratio and label after the entire schedule has been fixed."""
    p, q = map(int, expected)
    if p * q != n or not p < q < 2 * p:
        raise ArithmeticError('Unexpected product or factor ratio')
    size = len(rows)
    hits = [i for i in range(size) if (size + i) * p <= size * q <= (size + i + 1) * p]
    if len(hits) != 1:
        raise ArithmeticError('This cohort requires a ratio strictly inside one bin')
    i = hits[0]
    row = rows[i]
    if row is None or not row.first <= row.a * p + row.b * q <= row.last:
        raise ArithmeticError('The public schedule lost the true trace')
    labels = sum(r.count() for r in rows if r is not None)
    distinct = distinct_count(rows)
    explicit = {(r.a, r.b, z) for r in rows if r is not None for z in range(r.first, r.last + 1)}
    if len(explicit) != distinct:
        raise ArithmeticError('Interval union disagrees with direct weighted-label enumeration')
    totals = dict(products=1, visits=size, summed_labels=labels, distinct_weighted_labels=distinct,
                  visits_plus_summed=size + labels, visits_plus_distinct=size + distinct,
                  empty_label_bins=sum(r is None or r.count() == 0 for r in rows),
                  clue_visits=1, clue_labels=row.count(), clue_visits_plus_labels=1 + row.count(),
                  true_labels_retained=1)
    witness = dict(bin=i, weights=[row.a, row.b], enclosure=[row.first, row.last],
                   true_label=row.a * p + row.b * q)
    return totals, witness


def study():
    # Decimal product keys are the scan inputs. Values are consulted only by the verifier.
    expected = json.loads(COHORT.read_text())['expected_factors']
    products = sorted(map(int, expected))
    if len(products) != 40:
        raise ArithmeticError('The fixed product cohort changed size')
    sample = products[0]
    depths = {}
    for depth in DEPTHS:
        totals = {p: Counter() for p in ('unit_sum', 'record_menu')}
        work = {p: Counter() for p in totals}
        example = {}
        for n in products:
            schedules, counters = scan(n, depth)
            for policy, rows in schedules.items():
                counts, witness = verify(n, expected[str(n)], rows)
                totals[policy].update(counts)
                work[policy].update(counters[policy])
                if n == sample:
                    example[policy] = dict(complete=counts, containing_bin=witness)
        depths[str(depth)] = dict(bins_per_product=1 << depth, denominator_cap=isqrt(4 * (1 << depth)),
                                  totals=totals, setup_and_row_selection=work, first_input_example=example)
    return dict(
        cohort='All 40 fixed synthetic products in quotient-strip-neighbor-certificate.json. The input is the decimal product key. No search-outcome selection.',
        schedule='At depth d, visit all 2^d closed equal bins in [1,2], even when inward coordinate rounding empties the bin. That visit costs one and contributes zero labels.',
        weights='Unit sum uses (1,1). For the second policy choose the smallest integer label count among geometric-secant continued-fraction records plus (1,1),(2,1), with b<=floor(2 sqrt(2^d)). The secant of the rounded coordinate interval is N/(xl*xh). Break ties by increasing b, then a.',
        measurement='Each visit costs one, plus the integers in the chosen inclusive trace enclosure before any screening. Merge intervals for identical (a,b) to count distinct (a,b,z) per product. Costs are summed across products. Separate setup counters charge factor bounds and every candidate row evaluated; they do not model complete runtime.',
        reference='After row selection only, identify the one bin containing the known factor ratio, count its labels under the identical row choice, and verify the true weighted sum is present. No discriminant or factor search is run. Independently enumerate the distinct triples for every input, depth and policy.',
        example_product=str(sample), expected_factors=expected, depths=depths)


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Complete ratio-cover counts differ from the stored receipt')
    print('Verified complete-cover costs and true weighted labels for 40 products at six depths.')
