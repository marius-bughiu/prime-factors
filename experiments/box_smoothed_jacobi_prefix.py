"""Certified box-smoothed prefix readings on four small, fixed quadratic characters."""

import argparse
import json
from decimal import Decimal, localcontext
from itertools import accumulate
from math import ceil, floor, isqrt
from pathlib import Path

from experiments.projective_word_moments import jacobi
from experiments.salie_reference import cosine_bounds
from experiments.signed_index_notches import Interval


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'box-smoothed-jacobi-prefix.json'
TOYS = {697: (12, 302, 691), 899: (19, 621), 33673: (2105, 4210), 37001: (2313, 4626)}
PHASE_BITS = 96


def box_weights(width, order):
    """Count bounded compositions with one exact sliding sum per output entry."""
    counts = [1]
    cells = 0
    for _ in range(order):
        following = []
        running = 0
        for j in range(len(counts) + width - 1):
            if j < len(counts):
                running += counts[j]
            if j >= width:
                running -= counts[j-width]
            following.append(running)
        cells += len(following)
        counts = following
    if sum(counts) != width**order:
        raise ArithmeticError('the box translation counts lost mass')
    return counts, cells


def phase(numerator, denominator):
    lo, hi = cosine_bounds(numerator, denominator, PHASE_BITS)
    return Interval(lo, hi) / Interval(1 << PHASE_BITS)


def half_turn_sine(j, n):
    return phase(n-2*j, 4*n)


def integral_power(value, exponent):
    result = Interval(1)
    for _ in range(exponent):
        result = result*value
    return result


def measure(n, length):
    """Recover one half-open prefix; only the fixed odd squarefree toys are supported."""
    if n not in TOYS or not 0 <= length <= n:
        raise ValueError('expected a listed small modulus and a cutoff within its period')
    order = (8*n-1).bit_length()
    width = 1 + isqrt((n-1)//order)
    modes = (n+width-1)//width
    counts, cells = box_weights(width, order)
    span = len(counts)-1
    denominator = width**order
    if not (span < n and 2*modes-1 <= n):
        raise ArithmeticError('toy schedule unexpectedly wraps a strip or repeats a mode')
    symbols = {}

    def symbol(j):
        residue = j%n
        if residue not in symbols:
            symbols[residue] = jacobi(residue, n)
        return symbols[residue]

    numerator = 0
    for j, mass in enumerate(accumulate(counts[:-1])):
        numerator += (denominator-mass)*(symbol(j)-symbol(length+j))
    edge_sites = len(symbols)
    with localcontext() as ctx:
        ctx.prec = 65
        root = Decimal(n).sqrt()
        scale = Interval(2)/Interval(root.next_minus(), root.next_plus())
        running = Interval(numerator)/Interval(denominator)
        for k in range(1, modes):
            sign = symbol(k)
            if not sign:
                continue
            sine = half_turn_sine(k, n)
            window = half_turn_sine(k*length, n)/sine
            box = half_turn_sine(k*width, n)/(Interval(width)*sine)
            angle = k*(length-1+span)
            direction = (phase(angle, 2*n) if n%4 == 1 else half_turn_sine(angle, n))
            running += Interval(sign)*scale*window*integral_power(box, order)*direction
        if (running.upper-running.lower).next_plus() >= Decimal('1e-20'):
            raise ArithmeticError('retained spectral terms exceeded their numerical allowance')
        result = running.padded((Interval(n)/Interval(2**order)).upper)
        low, high = ceil(result.lower), floor(result.upper)
        if low != high:
            raise ArithmeticError('the enclosure failed to isolate an integer')
    direct = max(0, length-1)
    complement = n-length
    reference = sum(jacobi(j, n) for j in range(1, length))
    if low != reference:
        raise ArithmeticError('isolated integer differs from the independent direct prefix')
    return dict(n=n, length=length, value=low, order=order, box_width=width,
                translation_span=span, positive_frequencies=modes-1, edge_sites=edge_sites,
                distinct_symbol_sites=len(symbols), direct_positive_terms=direct,
                shorter_direct_or_complement_terms=min(direct, complement),
                composition_cells=cells)


def replay():
    return dict(phase_bits=PHASE_BITS, decimal_digits=65, enclosure_width_before_tail_lt='1e-20',
                controls=[measure(n, length) for n, lengths in TOYS.items() for length in lengths])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        if json.loads(RECEIPT.read_text()) != result:
            raise SystemExit('box-smoothed Jacobi prefix replay differs from the receipt')
        print('All nine integer prefixes lie in the certified Fourier enclosures.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
