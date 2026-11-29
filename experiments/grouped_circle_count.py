"""Count strict positive wedge points by grouped reciprocal character sums.

On a run with level k = floor(p*x + q*D/x), the reciprocal quotient is
y = floor((k-p*x)/q). Thus floor((y+j)/4) = floor((k-p*x+j*q)/(4*q)).
The two remaining floor totals take x in the residue classes 1 and 3 mod 4.
"""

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


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'grouped-circle-count.json'
CHI = (0, 1, 0, -1)


def character_prefix(t):
    """The sum of chi_4 on 1 through t."""
    return ((t + 1) >> 1) & 1


def wedge_rows(d):
    """Geometric count by one integer square root per row."""
    rows = isqrt(d // 2)
    return sum(isqrt(d - x * x) for x in range(1, rows + 1)) - rows * (rows + 1) // 2


def wedge_columns(d):
    """Sum the complete triangle analytically and visit only its outer columns."""
    h = isqrt(d // 2)
    r = isqrt(d)
    return h * (h - 1) // 2 + sum(isqrt(d - b * b) for b in range(h + 1, r + 1))


def scalar_rows(d, left, right):
    # Process complete character periods without a per-row multiply or lookup.
    # Twice A(y) is the bit of y+1 with place value two.
    start = min(right + 1, left + ((1 - left) & 3))
    stop = start + 4 * ((right - start + 1) // 4)
    signed = twice_prefix = 0
    for x in range(start, stop, 4):
        a, b, c, e = d // x, d // (x + 1), d // (x + 2), d // (x + 3)
        signed += a - c
        twice_prefix += ((a + 1) & 2) + ((b + 1) & 2) + ((c + 1) & 2) + ((e + 1) & 2)
    total = signed + twice_prefix // 2
    for tail in (range(left, start), range(stop, right + 1)):
        for x in tail:
            y = d // x
            total += CHI[x & 3] * y + character_prefix(y)
    return total


def run_terms(left, right, level, p, q, euclid):
    """Return two unsigned odd-lane totals and both shifted all-row floors."""
    length = right - left + 1

    def lane(residue):
        first = left + ((residue - left) & 3)
        count = (right + 4 - first) // 4
        return floor_sum(count, q, -4 * p, level - p * first, euclid)

    intercept = level - p * left
    return (lane(1), lane(3),
            floor_sum(length, 4 * q, -p, intercept + 3 * q, euclid),
            floor_sum(length, 4 * q, -p, intercept + q, euclid))


def grouped(d, scalar_block=16):
    """Return the exact geometric count and the work of its character computation."""
    if d < 0 or scalar_block < 1:
        raise ValueError('Expected a nonnegative cutoff and a positive scalar block width')
    work = Counter()
    euclid = Work()
    c = ceil_cuberoot(d, work)
    end = isqrt(d)
    diagonal = isqrt(d // 2)
    # Consecutive dyadic shells up through the scalar fallback form one prefix.
    width = 1 << scalar_block.bit_length()
    first_grouped = width * c
    scalar_end = min(end, max(0, first_grouped - 1))
    total = scalar_rows(d, 1, scalar_end)
    work['scalar_rows'] = scalar_end
    while c and width * c <= end:
        start = width * c
        stop = min(end, 2 * start - 1)
        for a in range(start, stop + 1, width):
            b = min(a + width - 1, stop)
            if b - a + 1 <= scalar_block:
                total += scalar_rows(d, a, b)
                work['scalar_rows'] += b - a + 1
                continue
            work['grouped_blocks'] += 1
            for l, r, k, p, q in runs(d, a, b, width, work):
                u, v, h, j = run_terms(l, r, k, p, q, euclid)
                total += u - v + h - j
                work['runs'] += 1
                work['grouped_rows'] += r - l + 1
        width *= 2
    work['floor_sum_calls'] = 4 * work['runs']
    work['floor_sum_states'] = euclid.euclidean_steps
    work['variable_quotients_and_divmods'] = (work['scalar_rows'] + work['cf_divmods']
        + work['level_endpoint_quotients'] + work['threshold_endpoint_quotients']
        + 3 * euclid.euclidean_steps)
    work['integer_square_roots'] = 2 + work['level_square_roots']
    if work['scalar_rows'] + work['grouped_rows'] != end:
        raise ArithmeticError('Incomplete reciprocal row coverage')
    double_wedge = total - end * character_prefix(end) - end - diagonal
    if double_wedge < 0 or double_wedge % 2:
        raise ArithmeticError('Invalid strict wedge count')
    return double_wedge // 2, work


def control(bits, scalar_block=16):
    d = (1 << bits) - 17
    value, work = grouped(d, scalar_block)
    if value != wedge_rows(d) or value != wedge_columns(d):
        raise ArithmeticError(f'Direct wedge count disagrees at {d}')
    return dict(bits=bits, cutoff=str(d), wedge=str(value), scalar_block_limit=scalar_block,
                geometric_rows=isqrt(d // 2), geometric_columns=isqrt(d) - isqrt(d // 2),
                reciprocal_rows=isqrt(d), grouped_work=dict(work))


def study():
    # Illustrate the four readings on the first grouped run of the 40-bit control.
    d = (1 << 40) - 17
    work = Counter()
    a = 32 * ceil_cuberoot(d, work)
    left, right, k, p, q = next(runs(d, a, a + 31, 32, work))
    u, v, h, j = run_terms(left, right, k, p, q, Work())
    if u - v + h - j != scalar_rows(d, left, right):
        raise ArithmeticError('Worked run differs from its scalar rows')
    return dict(
        selection='For each fixed bit width b use D=2^b-17 and scalar fallback width 16.',
        accounting='A scalar character row uses one division. A Euclidean floor-sum state uses '
                   'two divmods and one height division. Counts also include slope and endpoint '
                   'divisions and the square roots for the reciprocal cutoff, diagonal and levels. '
                   'Fixed small denominators, additions, multiplications and comparisons are '
                   'outside the variable quotient count. Geometric evaluation uses one integer '
                   'square root per positive row plus one to find the final row. The column '
                   'scan uses one per outer column and two to locate its endpoints. All inner '
                   'columns are summed as a triangle.',
        worked_run=dict(cutoff=str(d), left=left, right=right, level=k, p=p, q=q,
                        lane_1=u, lane_3=v, shifted_by_3=h, shifted_by_1=j,
                        signed_total=u-v+h-j),
        controls=[control(bits) for bits in (24, 32, 40)])


def timings(bits, repeats, scalar_block):
    d = (1 << bits) - 17
    calls = dict(geometric_rows=lambda: (wedge_rows(d), None),
                 geometric_columns=lambda: (wedge_columns(d), None),
                 grouped=lambda: grouped(d, scalar_block))
    samples = {name: [] for name in calls}
    expected = None
    grouped_work = None
    for repeat in range(repeats):
        for name in (list(calls) if repeat % 2 == 0 else list(reversed(calls))):
            start = process_time_ns()
            value, work = calls[name]()
            samples[name].append(process_time_ns() - start)
            if expected is not None and expected != value:
                raise ArithmeticError('Timed counts disagree')
            expected = value
            if work is not None:
                grouped_work = dict(work)
    return dict(bits=bits, scalar_block_limit=scalar_block, repeats=repeats, cutoff=str(d),
                python=platform.python_version(), machine=platform.machine(),
                wedge=str(expected), geometric_rows=isqrt(d // 2),
                geometric_columns=isqrt(d) - isqrt(d // 2), grouped_work=grouped_work,
                median_cpu_seconds={name: round(median(times)/1e9, 6)
                                    for name, times in samples.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--timings', type=int, metavar='BITS')
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--scalar-block', type=int, default=16)
    args = parser.parse_args()
    if args.timings is not None:
        if args.timings < 5 or args.repeats < 1 or args.scalar_block < 1:
            parser.error('timing requires at least five bits and positive repeats and scalar width')
        print(json.dumps(timings(args.timings, args.repeats, args.scalar_block), indent=2))
    elif args.check:
        if study() != json.loads(RECEIPT.read_text()):
            raise SystemExit('The grouped circle count receipt differs')
        print('Verified exact grouped circle counts against geometric row and column counts.')
    else:
        print(json.dumps(study(), indent=2))


if __name__ == '__main__':
    main()
