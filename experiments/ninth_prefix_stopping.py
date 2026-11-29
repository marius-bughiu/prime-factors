"""Measure the first prefix giving a unique five-bit sum at four bounded widths."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path

from experiments.regulator_trace_controls import jacobi

FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/ninth-prefix-stopping.json'


def word(p, q, width):
    return sum(((j*(p*q)//width + j*p//width + j*q//width) % 2) << (j-1)
               for j in range(1, width//9+2))


def panel(n, width):
    rows = []
    for p in range(1, width, 2):
        q = (n*pow(p, -1, width)) % width
        total = p+q
        signed = (total if total%8 == 2 else -total) % 32
        rows.append((word(p, q, width), signed))
    return rows


def remaining(rows, observed, j):
    mask = (1 << j)-1
    return {total for bits, total in rows if bits & mask == observed & mask}


def study_width(width):
    last = width//9+1
    counts = [0]*(last+1)
    for n in range(1, width, 8):
        rows = panel(n, width)
        # Partition every remaining input by its actual observations. The first
        # singleton answer set is the earliest sound point on this ordered grid.
        pending = Counter(rows)
        for j in range(last+1):
            mask = (1 << j)-1
            answers = defaultdict(set)
            for bits, total in pending:
                answers[bits & mask].add(total)
            resolved = [state for state in pending if len(answers[state[0] & mask]) == 1]
            counts[j] += sum(pending.pop(state) for state in resolved)
        if pending:
            raise ArithmeticError(f'unresolved cases at width {width}, product remainder {n}')
    total = sum(counts)
    weighted = sum(j*count for j, count in enumerate(counts))
    return dict(width=width, ordered_residue_pairs=total, by_last_numerator=counts,
                mean_cutoff_fraction=str(Fraction(weighted, width*total)))


def direct(p, q, width=128):
    n = p*q
    rows = panel(n%width, width)
    observed = position = signed_total = 0
    for j in range(1, width//9+2):
        stop = j*n//width
        for x in range(position+1, stop+1):
            signed_total += jacobi(x, n)
        position = stop
        observed |= (signed_total % 2) << (j-1)
        answers = remaining(rows, observed, j)
        if len(answers) == 1:
            return dict(n=str(n), factors=[str(p), str(q)], width=width,
                        last_numerator=j, positions=position, signed_sum=answers.pop())
    raise ArithmeticError(f'no unique answer for {n}')


def study():
    return dict(widths=[study_width(w) for w in (64, 128, 256, 512)],
                direct_controls=[direct(p, q) for p, q in ((17, 41), (29, 37), (257, 521), (3, 1283))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(FIXTURE.read_text()):
            raise SystemExit('prefix stopping census changed')
        print('Verified four stopping histograms and four direct prime-product scans.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
