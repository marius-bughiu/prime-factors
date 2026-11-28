"""Check the complete Lehman square list against a prediction using the two known factors."""

import argparse
import hashlib
import json
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
from typing import NamedTuple

from experiments.continued_square import convergents
from experiments.quotient_strip_convergents import small_prime
from experiments.quotient_strip_lehman_support import (
    FIXTURE as SUPPORT_FIXTURE, cube_root, integer_radius_levels,
)


FIXTURE = SUPPORT_FIXTURE.with_name('quotient-strip-all-hits.json')


class Allocation(NamedTuple):
    a: int
    b: int
    k: int
    z: int
    error: int

    def scaled(self, c):
        return (c*c*self.k, c*self.z, c*abs(self.error))


def allocation(p, q, a, b):
    return Allocation(a, b, a*b, a*p+b*q, a*p-b*q)


def public_squares(n):
    """Scan every original two-endpoint column, with only its parity/mod-four rule."""
    r = cube_root(n, Counter())
    rows = []
    labels = 0
    for k in range(1, r+1):
        rad = 4*k*n
        denominator = 8*k*(r+1)
        low = isqrt(rad-1)+1
        high = isqrt(rad*(denominator+1)**2)//denominator
        step, residue = (4, k+n) if k%2 else (2, 1)
        sums = range(low+(residue-low)%step, high+1, step)
        labels += len(sums)
        for z in sums:
            disc = z*z-rad
            d = isqrt(disc)
            if d*d == disc:
                factor = gcd(z+d, n)
                if factor <= 1 or factor >= n or n%factor:
                    raise ArithmeticError('A square failed the proper-gcd check on this semiprime')
                rows.append((k, z, d))
    return r, rows, labels


def first_crossing(p, q, t, cutoff):
    """Trace the hidden Euclidean remainders alongside their canonical convergents."""
    dividend, divisor = q, p
    crossing = None
    for a, b in convergents(q, p):
        dividend, divisor = divisor, dividend%divisor
        row = allocation(p, q, a, b)
        if abs(row.error) != divisor:
            raise ArithmeticError('Convergent cross-product differs from the Euclidean remainder')
        if crossing is not None:
            return crossing, row, 'advance'
        if divisor <= t:
            return row, row, 'below'
        if divisor == t+1:
            crossing = row
            if row.k <= cutoff:
                return row, row, 'accept_boundary'
    raise ArithmeticError('Euclidean sequence ended before a winning primitive row')


def opposite_row(p, q, r, first, t, cutoff):
    """Test the last opposite-sign solution of av−bu=sign(error) under uv≤r."""
    a, b, k, _, error = first
    sign = 1 if error > 0 else -1
    v0 = sign*pow(a, -1, b)%b if b > 1 else 1
    u0 = (a*v0-sign)//b
    if min(u0, v0) < 1 or a*v0-b*u0 != sign:
        raise ArithmeticError('Invalid initial determinant-one solution')
    initial_error = u0*p-v0*q
    if sign*initial_error >= 0 or u0*v0 > r:
        return None
    # (u₀+ja)(v₀+jb) ≤ r bounds j by a quadratic. The signed error changes
    # by error each step. Its magnitude decreases until it changes sign.
    linear = a*v0+b*u0
    by_product = (isqrt(linear*linear + 4*k*(r-u0*v0))-linear)//(2*k)
    by_sign = (-sign*initial_error-1)//abs(error)
    j = min(by_product, by_sign)
    row = allocation(p, q, u0+j*a, v0+j*b)
    return row if abs(row.error) <= t+int(row.k <= cutoff) else None


def predict(p, q, r):
    lower, upper, cutoff = integer_radius_levels(p*q, r)
    t = isqrt(lower)
    if upper != (t+1)**2:
        raise ArithmeticError('Unexpected integer gap radii')
    crossing, first, branch = first_crossing(p, q, t, cutoff)
    bases = [first]
    second = opposite_row(p, q, r, first, t, cutoff)
    if second is not None:
        if (second.k <= first.k or second.error*first.error >= 0
                or abs(first.a*second.b-first.b*second.a) != 1):
            raise ArithmeticError('The second primitive row violates the order or determinant bound')
        bases.append(second)
    rows = []
    for base in bases:
        d = abs(base.error)
        # Every admitted odd scale belongs to an initial segment. The larger
        # radius is available only while the scaled multiplier stays below K+1.
        ordinary = min(isqrt(r//base.k), t//d)
        larger = min(isqrt(min(r,cutoff)//base.k), (t+1)//d)
        for c in range(1, max(ordinary,larger)+1, 2):
            rows.append(base.scaled(c))
    if len(bases) == 2 and len(rows) != 2:
        raise ArithmeticError('Two primitive directions coexist with a nontrivial multiple')
    return sorted(rows), bases, crossing, branch, t, cutoff


def check(n, expected_first=None):
    r, actual, label_count = public_squares(n)
    if not actual or (expected_first is not None and list(actual[0]) != expected_first):
        raise ArithmeticError('Independent public sweep missed its expected first square')
    _, z, d = actual[0]
    divisor = gcd(z+d, n)
    p, q = sorted((divisor, n//divisor))
    if p*q != n or not (p < q <= 2*p and small_prime(p) and small_prime(q)):
        raise ArithmeticError('Recovered factors violate the balanced prime controls')
    predicted, bases, crossing, branch, t, cutoff = predict(p, q, r)
    if bases[0].scaled(1) != actual[0] or predicted != actual:
        raise ArithmeticError(f'Hidden-factor prediction disagrees with the ordered public hits for {n}')
    counts = Counter(products=1, public_columns=r, public_labels=label_count,
                     successful_rows=len(actual), primitive_rows=len(bases),
                     odd_multiples=len(actual)-len(bases), two_primitives=int(len(bases) == 2),
                     products_with_multiples=int(len(actual) > len(bases)),
                     single_hit_products=int(len(actual) == 1))
    counts[branch] += 1
    if branch == 'advance' and cutoff > 0:
        counts['advance_with_positive_cutoff'] += 1
    detail = dict(n=str(n), factors=[str(p), str(q)], r=r, t=t, cutoff=cutoff, branch=branch,
                  crossing=list(crossing), primitive=[list(base) for base in bases],
                  public_hits=[list(row) for row in actual])
    return counts, detail


def census(products):
    total = Counter()
    digest = hashlib.sha256()
    for n, expected_first in products:
        counts, row = check(n, expected_first)
        total.update(counts)
        digest.update(json.dumps([n,row['public_hits']], separators=(',', ':')).encode('ascii')+b'\n')
    return dict(counts=total, ordered_hits_sha256=digest.hexdigest())


def prime_products(largest):
    primes = [p for p in range(17, largest+1) if small_prime(p)]
    return ((p*q, None) for p,q in combinations(primes, 2) if q <= 2*p)


def study():
    source = json.loads(SUPPORT_FIXTURE.read_text())['groups']
    fixed = [(int(row['n']), row['first']) for group in source.values() for row in group['records']]
    controls = dict(two_primitive=391, odd_multiple=899, advance=1363, advance_positive_cutoff=32743,
                    accept_upper_radius=96696851)
    return dict(
        scope=('The public scan tests every permitted sum in every classical Lehman column using only N. '
               'Afterward, the prediction takes both prime factors as input. It chooses the first '
               'Euclidean remainder within t+1, advancing one convergent if equality occurs beyond '
               'the cutoff. One opposite-sign determinant-one candidate and all admitted odd multiples '
               'complete the predicted list. Each ordered list and its first tuple are checked.'),
        allocation_fields=['a','b','multiplier','sum','signed error'],
        hit_fields=['multiplier','sum','nonnegative root'],
        published=census(fixed), small=census(prime_products(127)),
        controls={name:check(n)[1] for name,n in controls.items()})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true', help='also scan all balanced prime pairs from 17 to 2047')
    args = parser.parse_args()
    expected = json.loads(FIXTURE.read_text())
    if study() != expected['default']:
        raise SystemExit('The bounded first or complete square census differs from the fixture')
    if args.extended and census(prime_products(2047)) != expected['extended_through_2047']:
        raise SystemExit('The extended complete square census differs from the fixture')
    print('Verified every ordered square on 98 fixed products and 176 small balanced semiprimes.'
          + (' The extended 20,904-product census also passed.' if args.extended else ''))
