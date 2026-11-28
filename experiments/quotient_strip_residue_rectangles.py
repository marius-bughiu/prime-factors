"""Measure which weighted sums survive when both trace coordinates have known residues."""

import argparse
import json
import platform
from collections import Counter
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from statistics import median
from time import process_time_ns

from experiments import quotient_strip_neighbor_certificate as trace
from experiments.quotient_strip_width_holdout import WIDTHS, cohort as width_cohort


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-residue-rectangles.json'
MODULI = (1, 2, 8, 16, 24, 32, 64)
STAGES = ('initial', 'aligned', 'rectangle', 'box_content', 'line_range', 'line_content')
QR_MODULI = (64, 1021)


def square_tables():
    return {m: {x*x % m for x in range(m//2+1)} for m in QR_MODULI}


SQUARES = square_tables()


def value(direction, z, w):
    a, b, u, v = direction
    return (v*z-b*w)*(a*w-u*z)


def factor_pair(direction, z, w):
    a, b, u, v = direction
    sign = a*v-b*u
    return sign*(v*z-b*w), sign*(a*w-u*z)


def aligned(low, high, residue, modulus):
    return range(low+(residue-low) % modulus, high+1, modulus)


def unit_inverses(modulus):
    return [(x, pow(x, -1, modulus)) for x in range(modulus) if gcd(x, modulus) == 1]


def residue_table(direction, nmod, modulus, units=None):
    a, b, u, v = direction
    if units is None:
        units = unit_inverses(modulus)
    residues = []
    for x, inverse in units:
        y = nmod*inverse % modulus
        residues.append(((a*x+b*y) % modulus, (u*x+v*y) % modulus))
    return residues


def fixed_content(direction, z, w, m, nz, nw, work):
    """Exact gcd of differences on a mesh with nz and nw coordinate increments."""
    a, b, u, v = direction
    slope = a*v+b*u
    base = value(direction, z, w)
    diffs = []
    if nz:
        diffs.append(m*(slope*w-u*v*(2*z+m)))
    if nz >= 2:
        diffs.append(2*u*v*m*m)
    if nw:
        diffs.append(m*(slope*z-a*b*(2*w+m)))
    if nw >= 2:
        diffs.append(2*a*b*m*m)
    if nz and nw:
        diffs.append(m*m*slope)
    g = 0
    for difference in diffs:
        g = gcd(g, difference)
    work['base_products'] += 1
    work['gcd_updates'] += len(diffs)
    return base, g


def compatible(n, base, g):
    return (n-base) % g == 0 if g else n == base


def line_range(direction, n, z, ws, disc=None):
    a, b, u, v = direction
    k, s = a*b, a*v+b*u
    low, high = 2*k*ws[0]-s*z, 2*k*ws[-1]-s*z
    if disc is None:
        disc = z*z-4*k*n
    return max(0, low, -high)**2 <= disc <= max(low*low, high*high)


def factors_at_label(direction, n, z, xl, xh, disc=None):
    """Existing single-sum square test, with both signs and exact division."""
    a, b, _, _ = direction
    if disc is None:
        disc = z*z-4*a*b*n
    if disc < 0:
        return set()
    gap = isqrt(disc)
    if gap*gap != disc:
        return set()
    found = set()
    for sign in (-1, 1):
        x, rem = divmod(z+sign*gap, 2*a)
        if rem == 0 and xl <= x <= xh:
            y, rem = divmod(z-a*x, b)
            if rem == 0 and x*y == n:
                found.add((x, y))
    return found


def inspect(n, direction, box, labels, m, residues, work, *, prescreened=False):
    """QR-first calls pass a mapping from each surviving label to its precomputed discriminant."""
    zl, zh, wl, wh = box
    diagnostic = not prescreened
    stages = {s: set() for s in STAGES} if diagnostic else {}
    if diagnostic:
        stages['initial'].update(labels)
    direct, unresolved = set(), set()
    for rz, rw in residues:
        work['residue_pairs_visited'] += 1
        zs, ws = aligned(zl, zh, rz, m), aligned(wl, wh, rw, m)
        if not zs or not ws:
            continue
        active = [z for z in zs if z in labels]
        if not active:
            continue
        if diagnostic:
            stages['aligned'].update(active)
        work['nonempty_aligned_rectangles'] += 1
        bottom, top = trace.shared_extrema(direction, zs[0], zs[-1], ws[0], ws[-1], work)
        if not bottom <= n <= top:
            continue
        if diagnostic:
            stages['rectangle'].update(active)
        if len(zs) >= 3 and len(ws) >= 3:
            # A unit residue of x makes the full two-dimensional content exactly m.
            work['wide_content_checks_skipped'] += 1
        else:
            base, g = fixed_content(direction, zs[0], ws[0], m, len(zs)-1, len(ws)-1, work)
            if not compatible(n, base, g):
                work['rectangles_rejected_by_content'] += 1
                continue
        if diagnostic:
            stages['box_content'].update(active)
        for z in active:
            work['line_ranges'] += 1
            disc = labels[z] if prescreened else None
            if not line_range(direction, n, z, ws, disc):
                continue
            if diagnostic:
                stages['line_range'].add(z)
            if len(zs) > 1:
                base, g = fixed_content(direction, z, ws[0], m, 0, len(ws)-1, work)
                if not compatible(n, base, g):
                    continue
            if diagnostic:
                stages['line_content'].add(z)
            if len(ws) > 2:
                unresolved.add(z)
                continue
            for w in ws:
                work['short_lane_product_tests'] += 1
                # The content calculation already evaluated the first point of this line.
                if w == ws[0]:
                    xy = base
                    if not diagnostic:
                        work['short_lane_base_reuses'] += 1
                else:
                    xy = value(direction, z, w)
                if xy == n:
                    direct.add(factor_pair(direction, z, w))
    stages['unresolved'] = unresolved
    return stages, direct


def content_control():
    """Independent enumeration including singleton axes and sign changes."""
    verified = 0
    for d in (trace.Direction(1, 1, 1, 0), trace.Direction(5, 3, 3, 2),
              trace.Direction(5, 3, 2, 1)):
        for m, z, w, nz, nw in product((1, 2, 3, 8), (-3, 4), (-2, 5), range(5), range(5)):
            base, g = fixed_content(d, z, w, m, nz, nw, Counter())
            oracle = 0
            for i, j in product(range(nz+1), range(nw+1)):
                oracle = gcd(oracle, value(d, z+i*m, w+j*m)-base)
            if oracle != g:
                raise ArithmeticError('Finite mesh gcd differs from direct enumeration')
            verified += 1
    return verified


def screen(d):
    return d >= 0 and d % 64 in SQUARES[64] and d % 1021 in SQUARES[1021]


def scan_cohort(cohort, moduli):
    bins, _ = trace.schedule()
    totals, cache = {}, {}
    all_factors = {}
    for m in moduli:
        counts, work = Counter(), Counter(hybrid_square_root_tests=0)
        for p, q in cohort:
            n = p*q
            recovered, short_found = set(), set()
            for low, high, d in bins:
                a, b, u, v = d
                xl, xh = trace.factor_range(n, low, high)
                zl, zh = trace.trace_range(n, a, b, xl, xh, work, 'z')
                if zl > zh:
                    continue
                wl, wh = trace.trace_range(n, u, v, xl, xh, work, 'w')
                k = a*b
                step, residue = (4, k+n) if k % 2 else (2, 1)
                labels = {z for z in aligned(zl, zh, residue, step) if gcd(z, k) == 1}
                key = d, n % m, m
                if key not in cache:
                    cache[key] = residue_table(*key)
                    work['residue_tables_built'] += 1
                stages, direct = inspect(n, d, (zl, zh, wl, wh), labels, m, cache[key], work)
                for name, accepted in stages.items():
                    counts[name] += len(accepted)
                    ds = [z*z-4*k*n for z in accepted]
                    counts[name+'_after_mod64'] += sum(disc >= 0 and disc % 64 in SQUARES[64]
                                                         for disc in ds)
                    counts[name+'_after_mod64_1021'] += sum(screen(disc) for disc in ds)
                square_hits = {pair for z in stages['line_content']
                               for pair in factors_at_label(d, n, z, xl, xh)}
                reference = {pair for z in labels for pair in factors_at_label(d, n, z, xl, xh)}
                hybrid = {pair for pair in direct if xl <= pair[0] <= xh}
                for z in stages['unresolved']:
                    if screen(z*z-4*k*n):
                        work['hybrid_square_root_tests'] += 1
                        hybrid.update(factors_at_label(d, n, z, xl, xh))
                if reference != square_hits or reference != hybrid:
                    raise ArithmeticError('A filtered label was needed by the original square test')
                short_found.update(pair for pair in direct if xl <= pair[0] <= xh)
                recovered.update(square_hits)
            if recovered != {(p, q)} or not short_found <= recovered:
                raise ArithmeticError('Unexpected factors after the scan over all ratio bins')
            counts['products_recovered'] += 1
            counts['products_recovered_from_short_lanes'] += bool(short_found)
            all_factors[str(n)] = [str(v) for v in next(iter(recovered))]
        if counts['unresolved_after_mod64_1021'] != work['hybrid_square_root_tests']:
            raise ArithmeticError('Charged square-root count differs from executed tests')
        totals[str(m)] = dict(counts=dict(counts), work=dict(work))
    return totals, all_factors


def screened_labels(n, k, zl, zh, squares, work):
    step, residue = (4, k+n) if k % 2 else (2, 1)
    candidates = aligned(zl, zh, residue, step)
    work['label_gcds'] += len(candidates)
    lookup64 = lookup1021 = 0
    result = {}
    radicand = 4*k*n
    for z in candidates:
        if gcd(z, k) != 1:
            continue
        disc = z*z-radicand
        lookup64 += 1
        if disc < 0 or disc%64 not in squares[64]:
            continue
        lookup1021 += 1
        if disc%1021 in squares[1021]:
            result[z] = disc
    work.update(qr64_queries=lookup64, qr1021_queries=lookup1021, screened_labels=len(result))
    return result


def matched_search(ns, method):
    """Run one complete product-only search, with cold tables shared across its input batch."""
    if method not in ('single', 'hybrid'):
        raise ValueError('Unknown QR-first search')
    hybrid = method == 'hybrid'
    bins, setup = trace.schedule()
    squares = square_tables()
    work = Counter(qr_table_squares=sum(m//2+1 for m in QR_MODULI), discriminant_roots=0,
                   short_lane_product_tests=0, short_lane_base_reuses=0, wide_content_checks_skipped=0,
                   unit_setup_gcds=0, unit_setup_inverses=0, direction_tables=0, direction_table_entries=0)
    work.update({'schedule_'+k: v for k, v in setup.items()})
    units = []
    if hybrid:
        units = unit_inverses(64)
        work.update(unit_setup_gcds=64, unit_setup_inverses=len(units))
    tables = {}
    recovered = {}
    for n in ns:
        hits = set()
        for low, high, d in bins:
            a, b, u, v = d
            xl, xh = trace.factor_range(n, low, high)
            work.update(factor_endpoint_square_roots=2, factor_endpoint_divisions=2)
            zl, zh = trace.trace_range(n, a, b, xl, xh, work, 'z')
            if zl > zh:
                continue
            discs = screened_labels(n, a*b, zl, zh, squares, work)
            if not discs:
                continue
            if hybrid:
                wl, wh = trace.trace_range(n, u, v, xl, xh, work, 'w')
                key = d, n%64
                if key not in tables:
                    tables[key] = residue_table(d, key[1], 64, units)
                    work.update(direction_tables=1, direction_table_entries=len(units))
                stages, direct = inspect(n, d, (zl, zh, wl, wh), discs, 64, tables[key], work,
                                         prescreened=True)
                labels = stages['unresolved']
                hits.update((x, y) for x, y in direct if xl <= x <= xh)
            else:
                labels = discs
            work['discriminant_roots'] += len(labels)
            for z in labels:
                hits.update(factors_at_label(d, n, z, xl, xh, discs[z]))
        recovered[n] = hits
    return recovered, dict(work)


def checked_search(pairs, stages):
    products = [p*q for p, q in pairs]
    expected = {p*q: {(p, q)} for p, q in pairs}
    costs = {}
    for method, name in (('single', 'initial'), ('hybrid', 'unresolved')):
        recovered, counts = matched_search(products, method)
        if recovered != expected or counts['discriminant_roots'] != stages[name+'_after_mod64_1021']:
            raise ArithmeticError('QR-first search disagrees with a known factor or stage count')
        if (counts['qr64_queries'], counts['qr1021_queries'], counts['screened_labels']) != (
                stages['initial'], stages['initial_after_mod64'], stages['initial_after_mod64_1021']):
            raise ArithmeticError('Executed residue screens disagree with the independent stage census')
        costs[method] = counts
    for key in ('label_gcds', 'qr64_queries', 'qr1021_queries', 'screened_labels'):
        if costs['single'][key] != costs['hybrid'][key]:
            raise ArithmeticError('QR-first searches received different primary labels')
    return costs


def timings(repeats):
    if repeats <= 0:
        raise ValueError('Timing repetitions must be positive')
    groups = [('fixed', trace.products())] + [(str(bits), width_cohort(bits)) for bits in WIDTHS]
    results = {}
    for name, pairs in groups:
        ns = [p*q for p, q in pairs]
        expected = {p*q: {(p, q)} for p, q in pairs}
        methods = ('single', 'hybrid')
        samples = {m: [] for m in methods}
        for i in range(repeats+1):
            for method in (methods if i%2 else methods[::-1]):
                start = process_time_ns()
                recovered, _ = matched_search(ns, method)
                elapsed = process_time_ns()-start
                if recovered != expected:
                    raise ArithmeticError('Timed QR-first search lost a factor')
                if i:
                    samples[method].append(elapsed/1e6)
        results[name] = {m: median(ts) for m, ts in samples.items()}
    return dict(python=platform.python_version(), os=platform.system(), machine=platform.machine(),
                repetitions=repeats, clock='median process CPU milliseconds per complete cohort',
                policy='One warmup per method, alternating order. Includes counters, bins and cold lookup tables. Input generation and expected-factor comparisons are outside timing.',
                cohorts=results)


def study():
    fixed = trace.products()
    totals, all_factors = scan_cohort(fixed, MODULI)
    matched = {'fixed': checked_search(fixed, totals['64']['counts'])}
    independent = {}
    for bits in WIDTHS:
        pairs = width_cohort(bits)
        rows, expected = scan_cohort(pairs, (8, 64))
        matched[str(bits)] = checked_search(pairs, rows['64']['counts'])
        independent[str(bits)] = dict(results=rows, expected_factors=expected)
    return dict(sample='40 synthetic products in the earlier fixed cohort; all 32 bins tried for each.',
                labels='Unique first sums counted once per bin. QR columns apply the same discriminant screens to every stage.',
                costs='Operation counts include aligned classes, corner and edge bounds, content and short-lane products. The direct square-test reference is verification work.',
                content_controls=content_control(), expected_factors=all_factors, results=totals,
                width_sample='All 24 previously fixed prime pairs at each of four widths, with moduli 8 and 64.',
                independent_widths=independent, qr_first_search=matched,
                qr_first_costs='Both scans do the same gcd and quadratic-residue screens. The single sum tests each remaining discriminant once. The hybrid builds the modulo-64 unit inverse table once per batch, projects each direction and product residue once, and reads short pairs directly. short_lane_base_reuses counts exact equality tests that reuse the content base product.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timing', type=int, nargs='?', const=8, metavar='REPEATS',
                        help='time both complete QR-first searches with cold setup per cohort')
    args = parser.parse_args()
    if args.timing is not None:
        print(json.dumps(timings(args.timing), indent=2))
    elif study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Aligned trace study differs from the stored evidence')
    else:
        print('Verified residue filters and both QR-first searches on all five semiprime cohorts.')
