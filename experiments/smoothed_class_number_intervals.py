"""Enclose four small smoothed class-number readings with rational arithmetic.

Run as python3 -m experiments.smoothed_class_number_intervals. The fixed pi
precision and Taylor degree are chosen for these controls.
"""

import json
from fractions import Fraction
from math import ceil, floor, isqrt
from pathlib import Path

from .projective_word_moments import jacobi


# Mathlib's Real.pi_gt_d20 and Real.pi_lt_d20.
PI_LOW = Fraction(314159265358979323846, 10**20)
PI_HIGH = Fraction(314159265358979323847, 10**20)
SCALE = 2**48
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'smoothed-class-number-intervals.json'


def exponential_integral_bounds(x):
    """Taylor enclosures of exp(-x) and the integral of exp(-x u²) on [0,1]."""
    term = Fraction(1)
    exp_sum = integral = term
    for j in range(1, 41):
        term *= -x / j
        exp_sum += term
        integral += term / (2*j+1)
    # Taylor remainders of consecutive orders 39 and 40 have opposite signs.
    return (max(0, exp_sum-term), min(1, exp_sum)), (
        max(0, integral-term/81), min(1, integral))


def root_bounds(d):
    lower = isqrt(d*SCALE**2)
    return Fraction(lower, SCALE), Fraction(lower+1, SCALE)


def kernel_bounds(d, n, roots):
    """Expose pi and sqrt(d) as intervals before evaluating either kernel term."""
    low_root, high_root = roots
    low_x, high_x = PI_LOW*n*n/d, PI_HIGH*n*n/d
    exp_upper, integral_upper = (pair[1] for pair in exponential_integral_bounds(low_x))
    exp_lower, integral_lower = (pair[0] for pair in exponential_integral_bounds(high_x))
    low = 1 + low_root*exp_lower/(PI_HIGH*n) - 2*n*integral_upper/low_root
    high = 1 + high_root*exp_upper/(PI_LOW*n) - 2*n*integral_lower/high_root
    return max(0, low), high


def tail_bound(d, x, high_root):
    exp_upper = exponential_integral_bounds(PI_LOW*x*x/d)[0][1]
    return high_root*d*exp_upper/(2*PI_LOW**2*x*x)


def reading(n, count):
    roots = {d: root_bounds(d) for d in (4*n, 8*n)}
    low = high = 0
    for a in range(1, 2*count, 2):
        shared = jacobi(a, n)
        for d, sign in ((4*n, 1 if a % 4 == 1 else -1),
                        (8*n, 1 if a % 8 in (1, 3) else -1)):
            if shared:
                left, right = kernel_bounds(d, a, roots[d])
                if shared*sign < 0:
                    left, right = -right, -left
                low += floor(left*SCALE)
                high += ceil(right*SCALE)
    tail = sum(tail_bound(d, 2*count-1, r[1]) for d, r in roots.items())
    lower, upper = Fraction(low, SCALE)-tail, Fraction(high, SCALE)+tail
    first, last = ceil(lower/4), floor(upper/4)
    if first != last:
        raise ValueError('interval does not isolate one multiple of four')
    return lower, upper, first


def main():
    for case in json.loads(RECEIPT.read_text()):
        n, count = int(case['n']), case['odd_terms']
        lower, upper, result = reading(n, count)
        direct = sum(jacobi(a, n) for a in range(1, n//8+1))
        if direct != result or result != case['eighth_sum']:
            raise ValueError(f'direct eighth-prefix mismatch at {n}')
        if 'sixteenth_sum' in case:
            shorter = sum(jacobi(a, n) for a in range(1, n//16+1))
            if shorter != case['sixteenth_sum']:
                raise ValueError(f'direct sixteenth-prefix mismatch at {n}')
        bounds = [floor(1000*lower), ceil(1000*upper)]
        if bounds != case['class_interval_thousandths']:
            raise ValueError(f'class interval mismatch at {n}')
        print(f'{n}  odd terms {count}  class sum in '
              f'[{bounds[0]}/1000, {bounds[1]}/1000]  eighth {result}')


if __name__ == '__main__':
    main()
