"""Enclose the seven initial quadratic readings for three fixed small products."""

import argparse
import json
from decimal import Decimal, localcontext
from math import ceil, factorial, floor, isqrt
from pathlib import Path

from experiments.even_moment_pair_bounds import bernoulli_numbers, native_values
from experiments.regulator_trace_controls import jacobi
from experiments.salie_reference import pi_bounds
from experiments.signed_index_notches import Interval


PRODUCTS = (33, 65, 161)
ORDERS = tuple(range(0, 13, 2))
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'smoothed-even-moment-intervals.json'


def exp_interval(value):
    """Decimal.exp rounds to nearest. Adjacent endpoints enclose the exact result."""
    return Interval(value.lower.exp().next_minus(), value.upper.exp().next_plus())


def gaussian_integral(x, exp_minus_x):
    """Integrate exp(−x*u²) on [0,1] using positive terms after factoring exp(−x)."""
    term = total = Interval(1)
    index = 0
    while True:
        index += 1
        ratio = Interval(2)*x / Interval(2*index+1)
        term = term*ratio
        if ratio.upper < Decimal('0.5') and term.upper < Decimal('1e-75'):
            # The ratio only decreases, so the remainder from this term is ≤ 2*term.
            remainder = Interval(2)*term
            return exp_minus_x*(total + Interval(0, remainder.upper))
        total = total + term


def conductor(n, dyadic, pi, reference):
    d = dyadic*n
    root_value = Decimal(d).sqrt()
    root = Interval(root_value.next_minus(), root_value.next_plus())
    count = 3*(isqrt(d)+1)
    x0 = Interval(2*count-1)
    exponent = pi*x0*x0/Interval(d)
    if exponent.lower < 12:
        raise ArithmeticError('cutoff misses the analytic majorant domain')
    base_tail = root*Interval(d)*exp_interval(-exponent)/(Interval(2)*pi*pi*x0*x0)
    scales = [Interval(1)/root]
    for r in range(1, 7):
        scales.append(-scales[-1]*Interval((2*r-1)*d)/(Interval(2)*pi))
    sums = [Interval(0) for _ in ORDERS]
    unit_terms = 0
    for j in range(count):
        a = 2*j+1
        shared = jacobi(a, n)
        neg = a%8 in ((3, 7) if dyadic == 4 else (5, 7))
        sign = -shared if neg else shared
        if not sign:
            continue
        unit_terms += 1
        x = pi*Interval(a*a)/Interval(d)
        e = exp_interval(-x)
        increasing = e/x
        decreasing = root/Interval(a) - Interval(2)*gaussian_integral(x, e)
        for r in range(7):
            if r:
                increasing = (e + Interval(r)*increasing)/x
                decreasing = (e - x*decreasing)*Interval(2)/Interval(2*r-1)
            sums[r] = sums[r] + Interval(sign*a)*scales[r]*(increasing+decreasing)
    values = []
    widths = []
    for r, (interval, order) in enumerate(zip(sums, ORDERS)):
        radius = Interval(4*factorial(12)*d**r)*base_tail
        enclosed = interval.padded(radius.upper)
        lo, hi = ceil(enclosed.lower), floor(enclosed.upper)
        if lo != hi or lo != reference[order]:
            raise ArithmeticError(f'failed integer isolation at d={d}, order={-order}')
        values.append(str(lo))
        widths.append((enclosed.upper-enclosed.lower).next_plus())
    largest = max(widths)
    if largest >= 1:
        raise ArithmeticError('control interval unexpectedly has width ≥ 1')
    # Publish only a conservative decimal exponent so minor library versions need
    # not reproduce the final outward-rounded digit. Always round the width up.
    return dict(d=d, odd_positions=count, nonzero_positions=unit_terms,
                maximum_width_below_power_of_ten=largest.adjusted()+1, integers=values)


def replay():
    with localcontext() as ctx:
        ctx.prec = 100
        lower, upper = pi_bounds(350)
        pi = Interval(lower, upper)/Interval(1 << 350)
        bernoulli = bernoulli_numbers(13)
        rows = []
        for n in PRODUCTS:
            tame = [jacobi(a, n) for a in range(n)]
            for b in (4, 8):
                reference, _ = native_values(n, b, tame, ORDERS, bernoulli)
                rows.append(conductor(n, b, pi, reference))
    return dict(products=list(PRODUCTS), orders=[-u for u in ORDERS],
                decimal_precision=100, controls=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    receipt = replay()
    if args.check:
        if json.loads(RECEIPT.read_text()) != receipt:
            raise SystemExit('smoothed even-moment interval receipt differs')
        print('42 rounded readings match independent exact Bernoulli values')
    else:
        print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
