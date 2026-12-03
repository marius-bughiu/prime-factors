"""Match individual quadratic Frobenius orbits to actual coefficient rows."""

import unittest
from collections import defaultdict
from itertools import product

from tests.test_cubic_split_and_mixed import trace


def seed_rows(p, exponent, nonsquare):
    # Represent a+b*w in Fp[w] with w**2=nonsquare.
    def multiply(x, y):
        a, b = x
        c, d = y
        return (a*c + nonsquare*b*d) % p, (a*d + b*c) % p

    def power(x, n):
        value = (1, 0)
        for _ in range(n):
            value = multiply(value, x)
        return value

    rows = defaultdict(set)
    for a, b in product(range(p), range(1, p)):
        y = (a, b)
        conjugate = power(y, p)
        if power(y, exponent) not in (y, conjugate):
            continue
        norm, imaginary = multiply(y, conjugate)
        assert imaginary == 0 and norm != 0
        linear = pow(norm, -1, p)
        pair_sum = (y[0] + conjugate[0]) % p
        r = (linear + pair_sum) % p
        s = (norm + linear * pair_sum) % p
        rows[r, s].add(y)
    return rows


class CanonicalMixedCubicTests(unittest.TestCase):
    def test_exact_fibers_in_quadratic_coordinates(self):
        for p, q, nonsquare in ((3, 5, 2), (5, 7, 2), (7, 13, 3)):
            self.assertNotIn(nonsquare, {x*x % p for x in range(p)})
            actual = set()
            for r, s in product(range(p), repeat=2):
                base = [x for x in range(p) if (x**3 - r*x*x + s*x - 1) % p == 0]
                if len(base) != 1 or (3*base[0]**2 - 2*r*base[0] + s) % p == 0:
                    continue
                if trace(r, s, q, p) == r and trace(s, r, q, p) == s:
                    actual.add((r, s))
            rows = seed_rows(p, q, nonsquare)
            self.assertEqual(set(rows), actual)
            for seeds in rows.values():
                a, b = next(iter(seeds))
                self.assertEqual(seeds, {(a, b), (a, -b % p)})
            if (p, q) == (7, 13):
                self.assertEqual(actual, {(1, 1), (2, 4), (4, 2)})
