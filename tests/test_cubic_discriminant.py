"""Compare the integer Jacobi sign with direct root and derivative counts."""

import unittest
from collections import Counter
from math import gcd


def discriminant(r, s):
    return r * r * s * s - 4 * (r**3 + s**3) - 27 + 18 * r * s


def splitting(p, r, s):
    roots = [x for x in range(p) if (x**3 - r*x*x + s*x - 1) % p == 0]
    if any((3*x*x - 2*r*x + s) % p == 0 for x in roots):
        return "singular"
    return {0: "irreducible", 1: "mixed", 3: "split"}[len(roots)]


def jacobi(a, n):
    value = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                value = -value
        if a % 4 == n % 4 == 3:
            value = -value
        a, n = n % a, a
    return value if n == 1 else 0


class CubicDiscriminantTests(unittest.TestCase):
    def test_local_families(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            counts = Counter()
            for r in range(p):
                for s in range(p):
                    kind = splitting(p, r, s)
                    counts[kind] += 1
                    sign = {"singular": 0, "mixed": -1}.get(kind, 1)
                    self.assertEqual(jacobi(discriminant(r, s), p), sign)
            g = gcd(3, p - 1)
            self.assertEqual(counts["singular"], p - 1)
            self.assertEqual(2 * counts["mixed"], p * (p - 1))
            self.assertEqual(3 * counts["irreducible"], p*p + p + 1 - g)
            self.assertEqual(6 * counts["split"], (p - 1)**2 - 3*(p - 1) + 2*g)

    def test_public_sign(self):
        for p, q in ((3, 5), (5, 7), (7, 11)):
            n = p * q
            counts = Counter()
            for r in range(n):
                for s in range(n):
                    left, right = splitting(p, r, s), splitting(q, r, s)
                    expected = 0 if "singular" in (left, right) else (
                        1 if (left == "mixed") == (right == "mixed") else -1
                    )
                    symbol = jacobi(discriminant(r, s), n)
                    self.assertEqual(symbol, expected)
                    counts[symbol] += 1
            total = (p*p - p + 1) * (q*q - q + 1)
            self.assertEqual(2 * counts[1], total + 1)
            self.assertEqual(2 * counts[-1], total - 1)
            self.assertEqual(counts[0], n*n - total)
