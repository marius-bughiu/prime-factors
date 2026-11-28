"""Measure reuse of discriminants from already specified complete ratio covers."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd

from experiments.quotient_strip_cover_cost import DEPTHS, FIXTURE as COVER_FIXTURE, scan
from experiments.quotient_strip_neighbor_certificate import factor_range, trace_range
from experiments.quotient_strip_weight_records import rounded_trace


FIXTURE = COVER_FIXTURE.with_name('quotient-strip-discriminant-reuse.json')
POLICIES = ('unit_sum', 'record_menu')


def label_counts(n, rows):
    """Enumerate by bin, then by triple, product-and-label, and discriminant."""
    occurrences = Counter()
    visits = 0
    peak = 0
    for row in rows:
        visits += 1
        if row is not None:
            peak = max(peak, row.count())
            for z in range(row.first, row.last + 1):
                occurrences[row.a, row.b, z] += 1

    by_pair = defaultdict(list)
    for a, b, z in occurrences:
        by_pair[a*b, z].append((a, b))
    by_disc = defaultdict(list)
    for k, z in by_pair:
        by_disc[z*z - 4*k*n].append((k, z))

    counts = dict(products=1, bin_visits=visits, visits_plus_peak=visits+peak,
                  triple_insertions=sum(occurrences.values()), weight_products=len(occurrences),
                  discriminant_evaluations=len(by_pair), distinct_discriminants=len(by_disc),
                  nonnegative_discriminants=sum(d >= 0 for d in by_disc),
                  zero_discriminants=sum(d == 0 for d in by_disc))
    hist = dict(occurrences_per_triple=Counter(occurrences.values()),
                triples_per_pair=Counter(map(len, by_pair.values())),
                pairs_per_discriminant=Counter(map(len, by_disc.values())))
    if not by_disc:
        raise ArithmeticError('Expected an occupied bin on each fixed complete cover')
    zmax = max(z for _, z in by_pair)
    bounds = dict(min_z=min(z for _, z in by_pair), max_z=zmax, max_z_over_n=Fraction(zmax,n),
                  max_weight_product=max(k for k, _ in by_pair),
                  min_discriminant=min(by_disc), max_discriminant=max(by_disc))

    witnesses = []
    for d, pairs in by_disc.items():
        if len(pairs) == 1:
            continue
        # Recompute the equality by the difference of the two label squares.
        k0, z0 = pairs[0]
        for k, z in pairs[1:]:
            if z == z0 or (z-z0)*(z+z0) != 4*n*(k-k0):
                raise ArithmeticError('Invalid collision between distinct product-and-label pairs')
        triples = sorted((a,b,z) for k,z in pairs for a,b in by_pair[k,z])
        witnesses.append(dict(product=str(n), discriminant=d, triples=[list(t) for t in triples]))
    return counts, hist, bounds, witnesses


def accumulate(aggregate, sample):
    counts, hist, bounds, witnesses = sample
    aggregate['counts'].update(counts)
    for name, histogram in hist.items():
        aggregate['multiplicity'].setdefault(name, Counter()).update(
            {str(key): count for key, count in sorted(histogram.items())})
    extrema = aggregate['bounds']
    for name, value in bounds.items():
        operation = min if name.startswith('min_') else max
        extrema[name] = operation(value, extrema.get(name, value))
    aggregate['discriminant_collisions'].extend(witnesses)


def verify_factor(n, factors, rows):
    """Check the selected enclosure against a disclosed pair, after the scan."""
    p, q = map(int, factors)
    size = len(rows)
    if p*q != n or not p < q < 2*p:
        raise ArithmeticError('Invalid factor reference')
    i, remainder = divmod(size*(q-p), p)
    if remainder == 0:
        raise ArithmeticError('Reference ratio was expected inside a single bin')
    row = rows[i]
    if row is None:
        raise ArithmeticError('True factor bin has no coordinate')
    z = row.a*p + row.b*q
    if not row.first <= z <= row.last or z*z-4*row.a*row.b*n != (row.a*p-row.b*q)**2:
        raise ArithmeticError('True label or discriminant identity failed')


def alternative_weights():
    """Demonstrate the first projection merging two allowed, separately chosen rows."""
    n = 11626207
    size = 256
    readings = []
    work = Counter()
    for i, a, b in ((10,21,20), (218,28,15)):
        low, high = Fraction(size+i,size), Fraction(size+i+1,size)
        xl, xh = factor_range(n, low, high)
        work.update(factor_endpoint_roots=2, factor_endpoint_divisions=2)
        enclosure = trace_range(n, a, b, xl, xh, work, 'trace')
        _, reference = rounded_trace(n, (a,b), xl, xh)
        if tuple(enclosure) != reference or reference != (139758,139758):
            raise ArithmeticError('Independent extrema disagreed on the postselected rows')
        if not b <= a <= 2*b or b > 32 or gcd(a,b) != 1 or a*b != 420:
            raise ArithmeticError('Invalid alternative primitive weights')
        readings.append(dict(bin=i, weights=[a,b], coordinates=[xl,xh], enclosure=list(reference)))
    return dict(selection='Postselected alternative rows on the first cohort product. The fixed record-menu policy makes its own choices.',
                product=str(n), bins=size, denominator_cap=32, readings=readings,
                shared_pair=[420,139758], setup=work)


def study():
    previous = json.loads(COVER_FIXTURE.read_text())
    expected = previous['expected_factors']
    products = sorted(map(int, expected))
    groups = tuple(map(str, DEPTHS)) + ('pooled_depths',)
    reports = {g: {p: dict(counts=Counter(), multiplicity={}, bounds={},
                           discriminant_collisions=[]) for p in POLICIES} for g in groups}
    setup = {str(d): {p: Counter() for p in POLICIES} for d in DEPTHS}
    for n in products:
        # Keep factors out of every depth's row choice and label projections.
        scans = {}
        for depth in DEPTHS:
            g = str(depth)
            scans[g], work = scan(n, depth)
            for p in POLICIES:
                setup[g][p].update(work[p])
        for p in POLICIES:
            pooled = []
            for g, policies in scans.items():
                rows = policies[p]
                accumulate(reports[g][p], label_counts(n, rows))
                pooled.extend(rows)
            combined = label_counts(n, pooled)
            for witness in combined[3]:
                locations = []
                for a, b, z in witness['triples']:
                    locations.append([[int(g), i] for g, policies in scans.items()
                                      for i, r in enumerate(policies[p])
                                      if r and (a,b) == (r.a,r.b) and r.first <= z <= r.last])
                witness['depth_and_bin_per_triple'] = locations
            accumulate(reports['pooled_depths'][p], combined)
        for policies in scans.values():
            for rows in policies.values():
                verify_factor(n, expected[str(n)], rows)

    for g, policies in reports.items():
        for p, result in policies.items():
            bounds = result['bounds']
            bounds['max_z_over_n'] = str(bounds['max_z_over_n'])
            if g == 'pooled_depths':
                continue
            reference = previous['depths'][g]['totals'][p]
            if setup[g][p] != previous['depths'][g]['setup_and_row_selection'][p]:
                raise ArithmeticError('The public row-selection costs changed')
            counts = result['counts']
            if (counts['bin_visits'], counts['triple_insertions'], counts['weight_products']) != (
                    reference['visits'], reference['summed_labels'], reference['distinct_weighted_labels']):
                raise ArithmeticError('Explicit projection disagreed with the published interval-union census')
    return dict(cohort='All 40 product keys and both product-only row policies from quotient-strip-cover-cost.json.',
                counting='Each projection restarts for each product and policy. Per-depth scans are independent. The pooled group combines the six alternatives for each product before deduplication.',
                work='Triple insertions count all enclosed label occurrences. One weight product is formed per distinct triple, and one discriminant per distinct (a*b,z). Sign is tested for each distinct discriminant. The nonnegative count is the number of distinct square tests that could be requested. The diagnostic performs zero discriminant square tests. Projection costs exclude independent verification. Setup counters for the identical row selections are checked against quotient-strip-cover-cost.json.',
                peak='Visits plus the largest number of labels in a single bin, summed across products. In the pooled group, visits include all six schedules.',
                expected_factors=expected, groups=reports, alternative_rows=alternative_weights())


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Discriminant reuse differs from the recorded fixture')
    print('Verified weighted labels, product-and-label projections and discriminants for 40 complete-grid inputs.')
