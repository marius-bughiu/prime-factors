"""Finite local controls for the nine-field CM content classification."""

import unittest
from collections import Counter
from itertools import product
from math import gcd, isqrt

from test_cubic_hasse_content import translated_coefficients


CM_J = {
    -1: 1728, -2: 8000, -3: 0, -7: (-15)**3, -11: (-32)**3,
    -19: (-96)**3, -43: (-960)**3, -67: (-5280)**3, -163: (-640320)**3,
}


def model(j):
    if j == 1728:
        return -1, 0
    if j == 0:
        return 0, 1
    return 3*j*(1728-j), 2*j*(1728-j)**2


def character(value, prime):
    power = pow(value, (prime-1)//2, prime)
    return -1 if power == prime-1 else power


def trace(a, b, prime):
    return -sum(character(x**3 + a*x + b, prime) for x in range(prime))


def smooth(a, b, p):
    return (4*a**3 + 27*b*b) % p != 0


class CubicHasseCMCoverageTests(unittest.TestCase):
    def test_good_prime_point_counts(self):
        for p in range(5, 104, 2):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            for d, j in CM_J.items():
                a, b = model(j)
                if d % p and smooth(a, b, p):
                    with self.subTest(field=d, p=p):
                        self.assertEqual(trace(a, b, p) % p == 0, character(d, p) == -1)

    def test_all_nine_agree(self):
        p, q = 269, 509
        outputs = []
        for d, j in CM_J.items():
            a, b = model(j)
            self.assertTrue(smooth(a, b, p) and smooth(a, b, q))
            first, second = trace(a, b, p), trace(a, b, q)
            self.assertEqual(character(d, p) * character(d, q), 1)
            outputs.append((p if first % p == 0 else 1) * (q if second % q == 0 else 1))
        self.assertEqual(Counter(outputs), {1: 4, p*q: 5})

    def test_bad_model_can_change_the_actual_content(self):
        # Both curves have j=1728 and are isomorphic over Q. The second
        # deliberately acquires bad reduction at 5 under the integral scaling.
        n = 35
        for a, good, expected in ((-1, True, 7), (-5**4, False, 35)):
            self.assertEqual(smooth(a, 0, 5), good)
            self.assertTrue(smooth(a, 0, 7))
            self.assertEqual(character(-1, 5)*character(-1, 7), -1)
            self.assertEqual(gcd(n, *translated_coefficients(a, 0, n)), expected)
        self.assertEqual(character(-7, 7), 0)

    def test_independent_crt_histogram(self):
        # Components are enumerated individually; tuple frequencies multiply.
        dyadic = Counter((1 if u % 4 == 1 else -1, 1 if u in (1, 3) else -1)
                         for u in (1, 3, 5, 7))
        histogram = dict(dyadic)
        for p in (3, 7, 11, 19, 43, 67, 163):
            local = Counter(character(a, p) for a in range(1, p))
            histogram = {word+(bit,): count*weight
                         for (word, count), (bit, weight) in product(histogram.items(), local.items())}
        self.assertEqual(len(histogram), 512)
        self.assertEqual(set(histogram.values()), {7577955})
        self.assertEqual(sum(histogram.values()), 3879912960)


if __name__ == "__main__":
    unittest.main()
