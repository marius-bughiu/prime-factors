"""Count strict positive circle-wedge points with ordinary and diagonal columns."""

import argparse
import json
import platform
from math import isqrt
from pathlib import Path
from statistics import median
from time import process_time_ns

from experiments.grouped_circle_count import wedge_columns


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'two-chart-circle.json'


def support(d, r):
    """Maximize 2*B+floor(sqrt(D-B²)) using the two neighbors of 2*sqrt(D/5)."""
    b = isqrt((4 * d) // 5)
    a = isqrt(d - b*b)
    if b == r:
        return b, a
    other = isqrt(d - (b + 1)**2)
    # A tie favors the smaller B, which uses fewer parity-weighted diagonal rows.
    if 2 + other > a:
        return b + 1, other
    return b, a


def core_count(b, k):
    """Sum min(j-1,k-j) for 1≤j≤B in constant work."""
    t = min(b, (k + 1) // 2)
    extra = b - t
    return t*(t - 1)//2 + extra*(k - b) + extra*(extra - 1)//2


def parts(d, r, cmax, b, a):
    """Return the closed core, the outer columns, and the diagonal cap."""
    k = a + b
    core = core_count(b, k)
    outer = sum(isqrt(d - j*j) for j in range(b + 1, r + 1))
    double_d = 2 * d
    diagonal = sum((isqrt(double_d - c*c) + (c & 1)) >> 1
                   for c in range(k + 1, cmax + 1))
    return core, outer, diagonal


def two_chart(d):
    r = isqrt(d)
    cmax = isqrt(2 * d)
    b, a = support(d, r)
    return sum(parts(d, r, cmax, b, a))


def control(d):
    h, r, cmax = isqrt(d // 2), isqrt(d), isqrt(2 * d)
    b, a = support(d, r)
    k = a + b
    core, outer, diagonal = parts(d, r, cmax, b, a)
    wedge = core + outer + diagonal
    if wedge != wedge_columns(d):
        raise ArithmeticError('Two-chart and geometric-column totals disagree')
    return dict(cutoff=str(d), wedge=str(wedge), h=h, r=r, cmax=cmax, b=b, a=a, k=k,
                counts=dict(core=str(core), outer_columns=str(outer), diagonal_cap=str(diagonal)),
                column_scan_roots=r-h, column_setup_roots=2, outer_scan_roots=r-b,
                diagonal_scan_roots=cmax-k, two_chart_scan_roots=r-b+cmax-k,
                two_chart_setup_roots=4 + int(isqrt((4*d)//5) < r))


def study():
    return dict(
        selection='Use 0, 65, 1105 and D=2^b-17 for b=24,32,40. Choose the better of the '
                  'two integers nearest the continuous peak B=2*sqrt(D/5), comparing 2*B+A '
                  'and favoring the smaller B on a tie. The search uses only D.',
        accounting='Scan-root counts exclude setup. Columns use two setup roots. The two-chart '
                   'method uses roots for R and C, the floor of the continuous peak, and A on '
                   'one or two candidate columns. Counting the core takes a fixed number of '
                   'integer operations; each diagonal scan root also needs a parity adjustment.',
        controls=[control(d) for d in (0, 65, 1105, 2**24-17, 2**32-17, 2**40-17)])


def timings(bits, repeats):
    d = (1 << bits) - 17
    evaluators = {'columns': wedge_columns, 'two_chart': two_chart}
    samples = {name: [] for name in evaluators}
    expected = None
    for i in range(repeats):
        order = list(evaluators)
        if i % 2:
            order.reverse()
        for name in order:
            start = process_time_ns()
            value = evaluators[name](d)
            samples[name].append(process_time_ns() - start)
            if expected is not None and expected != value:
                raise ArithmeticError('Timed totals disagree')
            expected = value
    return dict(cutoff=str(d), bits=bits, repeats=repeats, python=platform.python_version(),
                machine=platform.machine(), wedge=str(expected),
                median_cpu_seconds={name: round(median(t)/1e9, 6) for name, t in samples.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--timings', type=int, metavar='BITS')
    parser.add_argument('--repeats', type=int, default=5)
    args = parser.parse_args()
    if args.timings is not None:
        if args.timings < 5 or args.repeats < 1:
            parser.error('Timing requires at least five bits and a positive number of repeats')
        print(json.dumps(timings(args.timings, args.repeats), indent=2))
    elif args.check:
        if study() != json.loads(RECEIPT.read_text()):
            raise SystemExit('The two-chart circle receipt differs')
        print('Verified all two-chart counts and square-root costs.')
    else:
        print(json.dumps(study(), indent=2))


if __name__ == '__main__':
    main()
