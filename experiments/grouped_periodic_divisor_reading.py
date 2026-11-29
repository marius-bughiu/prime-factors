"""Compute a period-eight weighted divisor prefix from the cutoff alone."""

import argparse
import json
import platform
from collections import Counter
from math import isqrt
from pathlib import Path
from statistics import median
from time import process_time_ns

from experiments.grouped_reciprocal_prefix import ceil_cuberoot, runs
from experiments.modular_hyperbola import Work, floor_sum


WEIGHTS = (0, 0, 0, 1, 0, 2, 0, 4)
TAIL = (0, 0, 0, 1, 1, 3, 3, 7)
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'grouped-periodic-divisor-reading.json'


def axis(y):
    return 7 * (y >> 3) + TAIL[y & 7]


def direct_rows(d, first, last, residue_only):
    """The complete periods in axis(y) vanish in the modulo-seven reading."""
    total = 0
    if residue_only:
        start = min(last + 1, first + ((-first) & 7))
        stop = start + 8 * ((last - start + 1) // 8)
        for x in range(start, stop, 8):
            u, v, w = d // (x + 3), d // (x + 5), d // (x + 7)
            total += (u + 2 * v + 4 * w + TAIL[(d // x) & 7] + TAIL[(d // (x + 1)) & 7]
                      + TAIL[(d // (x + 2)) & 7] + TAIL[u & 7] + TAIL[(d // (x + 4)) & 7]
                      + TAIL[v & 7] + TAIL[(d // (x + 6)) & 7] + TAIL[w & 7])
        for tail in (range(first, start), range(stop, last + 1)):
            for x in tail:
                y = d // x
                total += WEIGHTS[x & 7] * y + TAIL[y & 7]
    else:
        for x in range(first, last + 1):
            y = d // x
            total += WEIGHTS[x & 7] * y + TAIL[y & 7] + 7 * (y >> 3)
    return total


def direct(d, residue_only=False):
    if d < 0:
        raise ValueError('Expected a nonnegative cutoff')
    h = isqrt(d)
    total = direct_rows(d, 1, h, residue_only) - h * axis(h)
    return total % 7 if residue_only else total


def component(left, length, level, p, q, residue, euclid):
    """Sum the x-lane quotients and the positive y-lane counts on this run."""
    offset = (residue - left) & 7
    count = (length + 7 - offset) >> 3
    intercept = level - p * left
    lane = floor_sum(count, q, -8 * p, intercept - p * offset, euclid)
    column = floor_sum(length, 8 * q, -p, intercept + ((8 - residue) & 7) * q, euclid)
    return lane, column


def grouped(d, scalar_width=16, residue_only=False):
    if d < 0 or scalar_width < 1:
        raise ValueError('Expected a nonnegative cutoff and a positive scalar width')
    work = Counter()
    euclid = Work()
    c = ceil_cuberoot(d, work)
    h = isqrt(d)
    width = 1 << scalar_width.bit_length()
    cutoff = min(h, max(0, width * c - 1))
    total = direct_rows(d, 1, cutoff, residue_only)
    work['scalar_rows'] = cutoff
    while c and width * c <= h:
        start = width * c
        stop = min(h, 2 * start - 1)
        for a in range(start, stop + 1, width):
            b = min(a + width - 1, stop)
            if b - a + 1 <= scalar_width:
                total += direct_rows(d, a, b, residue_only)
                work['scalar_rows'] += b - a + 1
                continue
            work['grouped_blocks'] += 1
            for left, right, level, p, q in runs(d, a, b, width, work):
                length = right - left + 1
                for residue, coeff in ((3, 1), (5, 2), (7, 4)):
                    lane, column = component(left, length, level, p, q, residue, euclid)
                    total += coeff * (lane + column)
                work['runs'] += 1
                work['grouped_rows'] += length
        width *= 2
    if work['scalar_rows'] + work['grouped_rows'] != h:
        raise ArithmeticError('Incomplete row coverage')
    work['floor_total_calls'] = 6 * work['runs']
    work['floor_euclidean_states'] = euclid.euclidean_steps
    work['variable_divisions_and_divmods'] = (
        work['scalar_rows'] + work['cf_divmods'] + work['level_endpoint_quotients']
        + work['threshold_endpoint_quotients'] + 3 * euclid.euclidean_steps)
    work['integer_square_roots'] = 1 + work['level_square_roots']
    total -= h * axis(h)
    return (total % 7 if residue_only else total), work


def sieve_check(limit):
    """Evaluate every small prefix by adding the weight of d to all multiples."""
    coefficients = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for k in range(d, limit + 1, d):
            coefficients[k] += WEIGHTS[d & 7]
    total = 0
    runs_checked = 0
    for d, term in enumerate(coefficients):
        total += term
        value, work = grouped(d, 1)
        runs_checked += work['runs']
        if value != total or direct(d) != total or direct(d, True) != total % 7:
            raise ArithmeticError(f'Prefix disagrees with divisor sieve at {d}')
    return dict(last_cutoff=limit, cutoffs=limit + 1, grouped_runs=runs_checked)


def study():
    d = (1 << 40) - 17
    c = ceil_cuberoot(d, Counter())
    left, right, level, p, q = next(runs(d, 32 * c, 32 * c + 31, 32, Counter()))
    values = {}
    for residue in range(8):
        value = component(left, right-left+1, level, p, q, residue, Work())
        lane = sum(d // x for x in range(left, right+1) if x % 8 == residue)
        column = sum((d // x + ((8-residue) % 8)) // 8 for x in range(left, right+1))
        if value != (lane, column):
            raise ArithmeticError('Component disagrees with direct row enumeration')
        values[str(residue)] = list(value)
    examples = []
    for n in [44969, 47897, 45113, 38009, 437, 493]:
        exact = [grouped(cut, 1)[0] for cut in (n-1, n)]
        reads = [grouped(cut, 1, True)[0] for cut in (n-1, n)]
        if reads != [value % 7 for value in exact] or exact != [direct(n-1), direct(n)]:
            raise ArithmeticError('Adjacent exact and modular reading mismatch')
        code = (reads[1] - reads[0] - WEIGHTS[n & 7]) % 7
        labels = [[a,b] for a in (1,3,5,7) for b in (1,3,5,7) if a <= b
                  and a*b % 8 == n % 8 and (WEIGHTS[a]+WEIGHTS[b])%7 == code]
        if len(labels) != 1:
            raise ArithmeticError('No unique residue pair')
        examples.append(dict(n=str(n), prefixes=list(map(str, exact)), residues=reads,
                             code=code, classes=labels[0]))
    cutoff = 2**32 - 17
    value, work = grouped(cutoff)
    if value != direct(cutoff) or grouped(cutoff, residue_only=True)[0] != value % 7:
        raise ArithmeticError('Larger exact and modular reading mismatch')
    return dict(sieve=sieve_check(2048), worked_run=dict(cutoff=str(d), left=left, right=right,
                slope=[p,q], level=level, contributions=values), adjacent=examples,
                larger=dict(cutoff=str(cutoff), prefix=str(value), scalar_width=16,
                            direct_rows=isqrt(cutoff), work=dict(work)))


def timings(bits, repeats, scalar_width):
    results = []
    for size in bits:
        d = 2**size - 17
        samples = {'direct': [], 'grouped': []}
        values = {}
        for rep in range(repeats):
            engines = ('direct', 'grouped') if rep % 2 == 0 else ('grouped', 'direct')
            for engine in engines:
                start = process_time_ns()
                if engine == 'direct':
                    values[engine] = direct(d, True)
                else:
                    values[engine], work = grouped(d, scalar_width, True)
                samples[engine].append((process_time_ns() - start) / 1e9)
        if len(set(values.values())) != 1:
            raise ArithmeticError('Timing inputs disagree')
        results.append(dict(bits=size, cutoff=str(d), residue=values['direct'], scalar_width=scalar_width,
                            direct_rows=isqrt(d), work=dict(work),
                            cpu_seconds_median={k: round(median(v), 6) for k,v in samples.items()}))
    return dict(python=platform.python_version(), machine=platform.machine(), repeats=repeats, results=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--timings', action='store_true')
    parser.add_argument('--bits', type=int, nargs='+', default=[40, 48])
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--scalar-width', type=int, default=16)
    args = parser.parse_args()
    if args.timings:
        if args.repeats < 1 or args.scalar_width < 1 or any(bits < 5 for bits in args.bits):
            parser.error("Timing cutoffs require at least five bits, one repeat and positive scalar width")
        result = timings(args.bits, args.repeats, args.scalar_width)
    else:
        result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Periodic divisor reading receipt differs')
        print('Verified individual residue lanes, adjacent readings, and small divisor sieve.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
