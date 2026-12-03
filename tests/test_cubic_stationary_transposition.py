"""Count fixed roots of the product power independently in each stationary cubic."""

import unittest
from collections import Counter
from itertools import product
from math import gcd

from tests.test_cubic_discriminant import discriminant, splitting
from tests.test_cubic_discriminant_multiplier import multiplier
from tests.test_cubic_split_and_mixed import trace


def monic(values, p):
    values = [v % p for v in values]
    while values and values[-1] == 0:
        values.pop()
    if not values:
        return []
    inverse = pow(values[-1], -1, p)
    return [(v * inverse) % p for v in values]


def fixed_root_count(p, n, r, s):
    # For a squarefree cubic, degree gcd(f, X^n-X) counts fixed roots.
    a, b, c = 1, 0, 0
    for _ in range(n):
        a, b, c = c, (a - s * c) % p, (b + r * c) % p
    dividend, divisor = monic([-1, s, -r, 1], p), monic([a, b - 1, c], p)
    while divisor:
        while len(dividend) >= len(divisor):
            shift = len(dividend) - len(divisor)
            factor = dividend[-1]
            for i, coefficient in enumerate(divisor):
                dividend[i + shift] -= factor * coefficient
            dividend = monic(dividend, p)
        dividend, divisor = divisor, dividend
    return len(dividend) - 1


def local(p, q):
    kinds = Counter()
    stationary = 0
    for r, s in product(range(p), repeat=2):
        shape = splitting(p, r, s)
        if shape == "singular":
            continue
        if (trace(r, s, q, p), trace(s, r, q, p)) != (r, s):
            continue
        stationary += 1
        if fixed_root_count(p, p * q, r, s) == 1:
            kinds[shape] += 1
    return stationary, kinds


class CubicStationaryTranspositionTests(unittest.TestCase):
    def test_product_power_cycle_types(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
            for q in (2, 3, 4, 5, 7, 11, 13, 17, 19):
                with self.subTest(p=p, q=q):
                    _, kinds = local(p, q)
                    g = gcd(p - 1, q - 1)
                    self.assertEqual(2 * kinds["split"], gcd(p - 1, q * q - 1) - g)
                    self.assertEqual(2 * kinds["mixed"], gcd(p * p - 1, q - 1) - g)
                    self.assertEqual(kinds["irreducible"], 0)

    def test_stationary_rows_at_209(self):
        p, q = 11, 19
        n = p * q
        local_types = []
        for field in (p, q):
            answers = {}
            for r, s in product(range(field), repeat=2):
                if splitting(field, r, s) != "singular":
                    if (trace(r, s, n, field), trace(s, r, n, field)) == (r, s):
                        answers[r, s] = fixed_root_count(field, n, r, s) == 1
            self.assertEqual((len(answers), sum(answers.values())), (9, 6))
            local_types.append(answers)
        weights = Counter()
        for r, s in product(range(n), repeat=2):
            left = local_types[0].get((r % p, s % p))
            right = local_types[1].get((r % q, s % q))
            if left is not None and right is not None:
                self.assertEqual((trace(r, s, n, n), trace(s, r, n, n)), (r, s))
                reading = multiplier(r, s, n, n)
                self.assertEqual(gcd(discriminant(r, s), n), 1)
                self.assertEqual(reading % p, p - 1 if left else 1)
                self.assertEqual(reading % q, q - 1 if right else 1)
                self.assertEqual(reading not in (1, n - 1), left != right)
                weights[reading] += 1
        self.assertEqual(weights, {1: 9, 56: 18, 153: 18, 208: 36})
