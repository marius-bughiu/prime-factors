"""Compare public geometric-midpoint convergents with exhaustive weighted trace intervals."""

import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

from experiments.quotient_strip_neighbor_certificate import FIXTURE as NEIGHBOR_FIXTURE, factor_range, products


FIXTURE = NEIGHBOR_FIXTURE.with_name('quotient-strip-weight-records.json')


@lru_cache(maxsize=None)
def square_part(n):
    """Extract squares from small public weights and rational bin endpoints."""
    outside = radicand = 1
    prime = 2
    while prime*prime <= n:
        exponent = 0
        while n%prime == 0:
            n //= prime
            exponent += 1
        outside *= prime**(exponent//2)
        if exponent%2:
            radicand *= prime
        prime += 1
    return outside, radicand*n


def root_term(coefficient, argument):
    a, m = square_part(argument.numerator)
    b, n = square_part(argument.denominator)
    return {m*n: Fraction(coefficient)*a/(b*n)}


def difference(left, right):
    result = left.copy()
    for rad, coefficient in right.items():
        result[rad] = result.get(rad, 0)-coefficient
    return {r: c for r, c in result.items() if c}


@lru_cache(maxsize=None)
def sqrt_interval(rad, bits):
    n = rad << (2*bits)
    lower = isqrt(n)
    return lower, lower + int(lower*lower < n)


def compare(left, right):
    """Certify the sign by enclosing each square root between scaled integers."""
    terms = difference(left, right)
    if not terms:
        return 0
    for bits in (40, 96, 256):
        lo = hi = 0
        for rad, coefficient in terms.items():
            lower, upper = sqrt_interval(rad, bits)
            lo += coefficient*(lower if coefficient > 0 else upper)
            hi += coefficient*(upper if coefficient > 0 else lower)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
    raise ArithmeticError('Rational enclosures could not distinguish the widths')


def partial_quotients(square):
    """Exact simple continued fraction of the positive square root of a rational."""
    rad = square.numerator*square.denominator
    root = isqrt(rad)
    if root*root == rad:
        ratio = Fraction(root, square.denominator)
        x, y = ratio.as_integer_ratio()
        while y:
            yield x//y
            x, y = y, x%y
        return
    shift, denominator = 0, square.denominator
    while True:
        integer = (root+shift)//denominator
        yield integer
        shift = integer*denominator-shift
        denominator = (rad-shift*shift)//denominator


def record_menu(square, cap):
    menu = {(1, 1), (2, 1)}
    a0, a1, b0, b1 = 0, 1, 1, 0
    for digit in partial_quotients(square):
        a0, a1 = a1, a0+digit*a1
        b0, b1 = b1, b0+digit*b1
        if b1 > cap:
            break
        menu.add((a1, b1))
    return sorted(menu, key=lambda row: (row[1], row[0]))


@lru_cache(maxsize=None)
def all_weights(cap):
    return [(a, b) for b in range(1, cap+1) for a in range(b, 2*b+1) if gcd(a, b) == 1]


def ideal_width(row, low, high):
    a, b = row
    ratio = Fraction(a, b)
    left = root_term(a/low+b, low)
    right = root_term(a/high+b, high)
    peak, trough = (left, right) if ratio**2 >= low*high else (right, left)
    if low <= ratio <= high:
        trough = root_term(2, Fraction(a*b))
    return difference(peak, trough)


def best_width(rows, widths):
    best = rows[0]
    for row in rows[1:]:
        if compare(widths[row], widths[best]) < 0:
            best = row
    return best


def nearest(rows, square):
    best = rows[0]
    for row in rows[1:]:
        x, y = Fraction(*row), Fraction(*best)
        middle = (x+y)/2
        if (x < y and middle*middle > square) or (x > y and middle*middle < square):
            best = row
    return best


def ideal_scan(low, high, cap):
    rows = all_weights(cap)
    menu = record_menu(low*high, cap)
    widths = {row: ideal_width(row, low, high) for row in rows}
    best = best_width(rows, widths)
    if best_width(menu, widths) != best:
        raise ArithmeticError('Convergent menu missed the first minimum-width row')
    arithmetic = nearest(rows, ((low+high)/2)**2)
    geometric = nearest(rows, low*high)
    counts = Counter(bins=1, exhaustive_rows=len(rows), record_rows=len(menu),
                     arithmetic_optimal=int(compare(widths[arithmetic], widths[best]) == 0),
                     geometric_optimal=int(compare(widths[geometric], widths[best]) == 0),
                     different_nearest_weights=int(arithmetic != geometric))
    return counts, dict(bin=[str(low), str(high)], winner=list(best), nearest_arithmetic=list(arithmetic),
                        nearest_geometric=list(geometric))


def rounded_trace(n, row, xlo, xhi):
    """Exact real width and integer endpoints, without factoring n."""
    a, b = row
    endpoints = [a*x+Fraction(b*n, x) for x in (xlo, xhi)]
    upper, lower = max(endpoints), min(endpoints)
    if a*xlo*xlo <= b*n <= a*xhi*xhi:
        scale, small = square_part(a*b)
        rad = n*small
        root = isqrt(rad)
        bottom = {1: 2*scale*root} if root*root == rad else {rad: 2*scale}
        first = isqrt(4*a*b*n-1)+1
    else:
        bottom = {1: lower}
        first = -(-lower.numerator//lower.denominator)
    return difference({1: upper}, bottom), (first, upper.numerator//upper.denominator)


def rounded_scan(n, low, high, cap):
    xlo, xhi = factor_range(n, low, high)
    if xlo >= xhi:
        raise ValueError('The reference cohorts require a nondegenerate factor interval')
    theta = Fraction(n, xlo*xhi)
    menu = record_menu(theta*theta, cap)
    rows = all_weights(cap)
    widths, labels = {}, {}
    for row in rows:
        widths[row], labels[row] = rounded_trace(n, row, xlo, xhi)
    real = best_width(rows, widths)
    if real != best_width(menu, widths):
        raise ArithmeticError('Rounded factor endpoints changed the continuous record result')

    def count(row):
        lo, hi = labels[row]
        return max(0, hi-lo+1)

    best = min(rows, key=count)
    record = min(menu, key=count)
    menu_loss = count(record)-count(best)
    real_loss = count(real)-count(best)
    if not 0 <= menu_loss <= real_loss <= 1:
        raise ArithmeticError('Trace rounding lost more than one label')
    counts = Counter(bins=1, exhaustive_rows=len(rows), record_rows=len(menu),
                     minimum_integer_labels=count(best), minimum_real_row_extra_label=real_loss,
                     best_record_extra_label=menu_loss)
    details = dict(x=[xlo, xhi], effective_center=str(theta), menu=[list(r) for r in menu],
                   continuous_winner=list(real), integer_winner=list(best), integer_record=list(record),
                   winning_labels=list(labels[best]), record_labels=list(labels[record]))
    # Reveal divisors independently after each public direction has been selected.
    factors = {(x, n//x) for x in range(xlo, xhi+1) if n%x == 0}
    for p, q in factors:
        for (a, b), (lo, hi) in labels.items():
            if not lo <= a*p+b*q <= hi:
                raise ArithmeticError('True factor sum outside its rounded interval')
    return counts, details, factors


def study():
    bins = [(Fraction(32+i, 32), Fraction(33+i, 32)) for i in range(32)]
    ideal = {}
    for cap in (6, 16, 40):
        totals = Counter()
        for low, high in bins:
            counts, _ = ideal_scan(low, high, cap)
            totals.update(counts)
        ideal[str(cap)] = totals
    frontier = {}
    for e in (3, 5, 7, 9, 11, 13):
        den = 1<<e
        low = Fraction(isqrt(2*den*den)-1, den)
        _, first = ideal_scan(Fraction(1), 1+Fraction(1, den), 80)
        _, pell = ideal_scan(low, 2/low, 80)
        frontier[str(e)] = dict(near_equality=first, centered_at_sqrt2=pell)

    rounded, containing = Counter(), Counter()
    histogram = Counter()
    occupied_histogram = Counter()
    expected = {}
    for p, q in products():
        n = p*q
        recovered = set()
        for low, high in bins:
            counts, _, found = rounded_scan(n, low, high, 10)
            rounded.update(counts)
            label_count = str(counts['minimum_integer_labels'])
            histogram[label_count] += 1
            if found:
                occupied_histogram[label_count] += 1
                containing.update(counts)
            recovered.update(found)
        if recovered != {(p, q)}:
            raise ArithmeticError('Public bin census missed an expected factor pair')
        expected[str(n)] = [str(p), str(q)]
    _, example, found = rounded_scan(54227, Fraction(9, 8), Fraction(5, 4), 10)
    if found != {(211, 257)} or example['winning_labels'] != [3019, 3019] or example['record_labels'] != [467, 468]:
        raise ArithmeticError('Occupied one-label counterexample changed')
    example.update(n='54227', expected_factors=['211', '257'], bin=['9/8', '5/4'],
                   selection='Identified after a bounded search over pairs of distinct primes below 1000 and ratio bin widths 1/2 through 1/32. The replay selects weights before checking the factor pair.')
    return dict(
        rules='Enumerate reduced a/b in [1,2] by increasing b then a, and retain the first tie. The record menu uses ordinary convergents plus 1/1 and 2/1. All square-root comparisons use rational enclosures.',
        ideal='Before either rounding, minimize the continuous width divided by sqrt(N). The midpoint heuristics choose the nearest rational ratio under the same denominator cap.',
        rounded='40 fixed synthetic products and 32 public bins, denominator cap 10. First round x endpoints inward; the effective center is N/(xlo*xhi). Then count all integers between the ceiling of the trace minimum and the floor of its maximum, inclusively.',
        frontier_sample='At denominator cap 80 use first bin [1,1+1/2^e] and, separately, [low,2/low] with low=(floor(sqrt(2)*2^e)-1)/2^e.',
        ideal_grid=ideal, frontier=frontier, rounded_all_bins=rounded, rounded_factor_bins=containing,
        rounded_minimum_label_histogram=dict(all_bins=histogram, factor_bins=occupied_histogram),
        expected_factors=expected, postselected_rounding_counterexample=example)


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Weight record comparison differs from the recorded fixture')
    print('Verified weighted trace minima, midpoint choices and the one-label rounding loss.')
