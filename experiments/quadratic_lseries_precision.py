"""Enclose differences of two quadratic Dirichlet series at integer arguments."""

import json
from fractions import Fraction
from math import ceil, floor
from pathlib import Path

from .projective_word_moments import jacobi


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'quadratic-lseries-precision.json'


def enclosed_difference(left, right, twist, power, cutoff, scale):
    """Even coefficients vanish at either of the two even discriminants."""
    total = sum((Fraction(jacobi(twist * left, n) - jacobi(twist * right, n), n**power)
                 for n in range(1, cutoff + 1, 2)), Fraction())
    tail = Fraction(2, (power - 1) * cutoff**(power - 1))
    return [floor(scale * (total - tail)), ceil(scale * (total + tail))]


def main():
    receipt = json.loads(RECEIPT.read_text())
    left, right = map(int, receipt['products'])
    for row in receipt['readings']:
        bounds = enclosed_difference(left, right, row['twist'], row['power'],
                                     receipt['cutoff'], int(row['scale']))
        if bounds != row['outward_bounds']:
            raise SystemExit(f"L-series enclosure changed at {row['twist']}, {row['power']}")
        print(row['twist'], row['power'], bounds, row['scale'])


if __name__ == '__main__':
    main()
