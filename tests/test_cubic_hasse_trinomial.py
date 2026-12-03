"""Finite controls for the translated root coefficient and its modular recurrence."""

from itertools import product
from math import comb
import unittest

from tests.test_cubic_hasse_sextic import central, sextic


def trinomial(n):
    return sum(comb(n, 2*k) * comb(2*k, k) * 3**(n-k) for k in range(n//2+1))


def integer_coefficient(n):
    previous, current = 1, 3
    for k in range(n):
        numerator = 3*(2*k+3)*current + 3*(k+1)*previous
        previous, current = current, numerator//(k+2)
    return previous


def continuations(prefix, length, modulus):
    """Enumerate every continuation allowed by the equations, without division."""
    rows = {tuple(prefix)}
    for index in range(len(prefix), length):
        n = index-1
        rows = {row + (value,) for row in rows for value in range(modulus)
                if ((n+1)*value - 3*(2*n+1)*row[n]
                    - 3*n*row[max(n-1, 0)]) % modulus == 0}
    return rows


class CubicHasseTrinomialTests(unittest.TestCase):
    def test_root_scaling_and_positive_sum(self):
        for h in range(18):
            integer = trinomial(h)
            self.assertEqual(integer, integer_coefficient(h))
            for t in (1, -2, 4):
                self.assertEqual(central([-t**3, 0, 0, 1], h, t, 35),
                                 t**h*integer % 35)

    def test_all_block_solutions(self):
        for p in (2, 3, 5, 7):
            template = [trinomial(i) % p for i in range(p)]
            expected = {tuple(seed*term % p for seed in (1, a, b) for term in template)
                        for a, b in product(range(p), repeat=2)}
            self.assertEqual(continuations([1], 3*p, p), expected)

    def test_all_targets_after_true_mixed_prefix(self):
        p, q = 5, 7
        n = p*q
        h = (n-1)//2
        anchor = q*((p-1)//2)
        prefix = [trinomial(i) % n for i in range(anchor)]
        targets = {row[h] for row in continuations(prefix, h+1, n)}
        self.assertEqual(targets, set(range(0, n, p)))
        extended = continuations(prefix+[trinomial(anchor) % n], h+1, n)
        self.assertEqual({row[h] for row in extended}, {trinomial(h) % n})

    def test_mixed_zero_and_literal_cost(self):
        p, q = 191, 337
        n = p*q
        h = (n-1)//2
        a, b = (p-1)//2, (q-1)//2
        self.assertEqual((a, b, q*a, h), (95, 168, 32015, 32183))
        self.assertEqual([(trinomial(i) % p, trinomial(i) % q) for i in (a, b)],
                         [(0, 0), (183, 303)])
        for i in (a, b):
            self.assertEqual(sextic(i, -1, 1, n), trinomial(i) % n)
        value = integer_coefficient(h)
        self.assertEqual((value % n, value.bit_length()), (0, 86643))
        self.assertEqual((h-(2*h+2)//3+1, h//2+1), (10728, 16092))
