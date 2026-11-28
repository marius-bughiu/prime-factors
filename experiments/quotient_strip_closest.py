"""Compare a reusable multiplier table with the square-preserving strip scan."""

import argparse
import json
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from statistics import median
from time import process_time_ns

from experiments.quotient_strip_farey import public_controls
from experiments.quotient_strip_global_squares import MODULUS, SQUARE, SUM24, scan, targets
from experiments.quotient_strip_width_holdout import WIDTHS, cohort


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-closest.json'
LIMITS = (64, 512, 4096, 32768)


def build_table(bound):
    """Store s, k/s and the closest coprime pair A,B for every 1 ≤ k ≤ bound."""
    scales = [1] * (bound + 1)
    smaller = [1] * (bound + 1)
    work = Counter(setup_square_roots=1, gcd_tests=0, scale_writes=0, closer_pair_writes=0)
    root = isqrt(bound)
    for b in range(2, root + 1):
        for k in range(b*b, bound + 1, b*b):
            scales[k] = b
            work['scale_writes'] += 1
        for a in range(b+1, bound//b + 1):
            work['gcd_tests'] += 1
            if gcd(a, b) == 1:
                smaller[a*b] = b
                work['closer_pair_writes'] += 1
    entries = [(1, 1, 1, 1)]
    for k in range(1, bound + 1):
        s, b = scales[k], smaller[k]
        entries.append((s, k//s, k//b, b))
    work['entries'] = bound
    work['setup_quotients'] = 2*bound + max(0, root-1)
    return entries, work


def cutoff(n, lower, big, small):
    """Least integer allowed by the closest pair when its stationary point lies below L."""
    first = big*lower*lower
    other = small*n
    if first <= other:
        return 0
    return (first + other + lower-1) // lower


def screened_rows(n):
    """Common schedule and wheel; the stored events are replayed in their original order."""
    rows = []
    origin = None
    for j, left, right, u, v, low, high in targets(n):
        if origin is None:
            origin = left
        if left == right:
            rows.append((j, left, 0, 0, 0))
            continue
        product = u*v*n
        for z in range(low, high+1):
            disc = z*z - 4*product
            if disc >= 0 and SUM24[product % 24][z % 24] and SQUARE[disc % MODULUS] != -1:
                rows.append((j, u, v, z, disc))
    return origin, rows


def replay(n, origin, rows, table, screen, partner_cap=None, stop=False):
    lower = origin
    work = Counter()
    if partner_cap is not None:
        lower = max(origin, (n+partner_cap-1)//partner_cap)
        work['factor_bound_divisions'] = 1
    minima = {}
    squares, signals = [], []
    first = None
    for j, u, v, z, disc in rows:
        if v == 0:
            if n % u == 0 and first is None:
                first = (j, None, sorted((u, n//u)), work.copy())
                if stop:
                    break
            continue
        k = u*v
        scale = 1
        if screen != 'wheel':
            if k < len(table) and 0 < z < n:
                s, period, _, _ = table[k]
                work['weight_lookups'] += 1
                if period > 1:
                    work['scale_gcds'] += 1
                    scale = gcd(z, period)
                    if scale > 1:
                        work['scale_divisibility_tests'] += 1
                        if s % scale:
                            work['nonsquare_content'] += 1
                            continue
                if screen == 'closest':
                    reduced_k = k
                    if scale > 1:
                        reduced_k //= scale*scale
                        work['weight_divisions'] += 1
                    if reduced_k not in minima:
                        _, _, big, small = table[reduced_k]
                        minimum = cutoff(n, lower, big, small)
                        minima[reduced_k] = minimum
                        work['thresholds_built'] += 1
                        work['threshold_divisions'] += int(minimum != 0)
                    if z < scale*minima[reduced_k]:
                        work['below_closest_pair'] += 1
                        continue
            else:
                work['table_bypasses'] += 1
        reduced_disc = disc
        if scale > 1:
            reduced_disc //= scale*scale
            work['discriminant_divisions'] += 1
        work['discriminant_roots'] += 1
        root = isqrt(reduced_disc)
        if root*root != reduced_disc:
            continue
        root *= scale
        if root*root != disc:
            raise ArithmeticError('Incorrect scale for an integer square')
        squares.append((j, u, v, z, disc))
        for value in ((z-root, z+root) if root else (z,)):
            work['factor_gcds'] += 1
            factor = gcd(value, n)
            if 1 < factor < n:
                pair = sorted((factor, n//factor))
                signals.append((j, z, tuple(pair)))
                if first is None:
                    first = (j, z, pair, work.copy())
                break
        if stop and first is not None:
            break
    if first is None:
        raise ArithmeticError('No factor in the control interval')
    return first, work, squares, signals


def check_table(table):
    """Independent trial-divisor and square-root checks, including non-squarefree periods."""
    cases = 0
    for k in range(1, min(513,len(table))):
        s, period, big, small = table[k]
        factors = [(k//b, b) for b in range(1, isqrt(k)+1) if k%b == 0 and gcd(b,k//b) == 1]
        if (big, small) != factors[-1] or s != max(c for c in range(1,isqrt(k)+1) if k%(c*c) == 0):
            raise ArithmeticError('Multiplier table failed independent enumeration')
        for z in range(2*period):
            h = gcd(z, period)
            g = gcd(z*z, k)
            root = isqrt(g)
            if (h if s%h == 0 else None) != (root if root*root == g else None):
                raise ArithmeticError('Decoder disagrees with original weight gcd')
            cases += 1
    return cases


def products():
    groups = {str(2*b): [(p*q, [p,q], (1<<b)-1) for p,q in cohort(b)] for b in WIDTHS}
    for name, info in public_controls().items():
        n = int(info['n'])
        groups[name] = [(n, list(map(int,info['factors'])), (1<<((n.bit_length()+1)//2))-1)]
    return groups


def study():
    tables = {}
    setup = {}
    for limit in LIMITS:
        tables[limit], setup[str(limit)] = build_table(limit)
    result = {}
    for group, inputs in products().items():
        costs = {}
        for n, expected, cap in inputs:
            origin, rows = screened_rows(n)
            _, raw_hit, raw_squares, raw_signals = scan(n, 'raw')
            if raw_hit is None or raw_hit['factors'] != expected:
                raise ArithmeticError('Incorrect independent factor control')
            base = [('wheel', None, 'wheel', None)]
            variants = [(f'{limit}_{policy}', tables[limit], mode, upper)
                        for limit in LIMITS for policy, mode, upper in
                        [('content', 'content', None), ('balanced', 'closest', None),
                         ('width', 'closest', cap)]]
            for name, table, screen, partner_cap in base + variants:
                first, complete, squares, signals = replay(n, origin, rows, table, screen, partner_cap)
                if (squares != raw_squares or signals != raw_signals or
                        first[:3] != (raw_hit['block'], raw_hit['label'], expected)):
                    raise ArithmeticError(f'{group}: {name} changed the square or factor sequence')
                counts = costs.setdefault(name, dict(first=Counter(), complete=Counter()))
                counts['first'].update(first[3])
                counts['complete'].update(complete)
        result[group] = dict(products=len(inputs), costs=costs)
    return dict(scope='Original ascending blocks, post-wheel candidates in order. A factor cap is supplied only for width variants. Tables through the indicated bound are shared over inputs. Weights above it go directly to the original square test. Every complete square and factor transcript is checked against the raw scan.',
                costs='One-time table construction is listed separately. Online counts include scale gcds, threshold construction, extra divisions, discriminant roots and factor gcds. Block selection, its two range roots and the initial residue tests are common to the matched streams and omitted. Weight table lookups are counted.',
                table_setup=setup, checked_decoder_cases=check_table(tables[LIMITS[-1]]), groups=result)


def timings():
    """Warm solver-only timing; fixed post-wheel rows exclude common geometry from every method."""
    table, _ = build_table(4096)
    for name, data in products().items():
        prepared = [(n, cap, *screened_rows(n)) for n, _, cap in data]
        samples = {mode: [] for mode in ('wheel','content','closest')}
        for iteration in range(9):
            modes = list(samples)
            for mode in modes[iteration%3:] + modes[:iteration%3]:
                before = process_time_ns()
                for n, cap, origin, rows in prepared:
                    replay(n, origin, rows, table, mode, cap if mode == 'closest' else None, stop=True)
                samples[mode].append(process_time_ns()-before)
        print(name, {mode: round(median(times)/1e6,3) for mode,times in samples.items()})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timings', action='store_true')
    if parser.parse_args().timings:
        timings()
    elif study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Closest allocation receipt differs from the fixture')
    else:
        print('Verified the scale and closest-pair screens on 98 products.')
