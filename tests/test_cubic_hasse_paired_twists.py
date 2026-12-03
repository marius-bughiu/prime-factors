"""Opposite cubic twists and the gap-dependent exception integer."""
from collections import Counter
from math import comb, gcd, isqrt
import unittest

from experiments.cubic_paired_twists import opposite_values
from tests.test_cubic_hasse_sextic import sextic


def primes(lo, hi):
    return [n for n in range(lo, hi+1)
            if n >= 2 and all(n % d for d in range(2, isqrt(n)+1))]


def gap_values(m):
    values = [1, 1]
    for i in range(1, m):
        values.append(12*i*values[i] + 3*(2*i-1)**2*values[i-1])
    return values


def coefficients(p):
    """Integer binomial coefficients of the complete compressed polynomial."""
    a = (p-5)//6
    return [comb(p+1+3*j, 3*j+2)*comb(3*a+2, a-j) for j in range(a+1)]


def evaluate(coeff, x, q):
    out = 0
    for v in reversed(coeff):
        out = (out*x+v) % q
    return out


class CubicHassePairedTwistsTests(unittest.TestCase):
    def test_dense_cosets_and_actual_opposite_zeros(self):
        for p in (5, 11, 17, 23, 29, 47, 53, 233):
            coeff = coefficients(p)
            self.assertEqual(opposite_values(p), (sum(coeff), sum(coeff[::2])-sum(coeff[1::2])))
            a = (p-5)//6
            for q in primes(p//2+1, 2*p-1):
                if q % 3 != 1:
                    continue
                degree = min(a, (q-3-(p-1) % q)//3)
                for j, v in enumerate(coeff):
                    self.assertEqual(v % q != 0, j <= degree)
                roots = {x for x in range(1, q) if not evaluate(coeff, x, q)}
                for m in (2, 3, 4, 6):
                    if (q-1) % m:
                        continue
                    full = Counter(pow(x, m, q) for x in roots)
                    self.assertTrue(all(size < m or 2*m <= degree+1 for size in full.values()))
                if (p, q) == (233, 157):
                    self.assertEqual(sorted(pow(x, -1, q) for x in roots), [50, 107, 153])

    def test_composite_two_twist_counterexample(self):
        p, q = 2351, 1321
        n = p*q
        a, b = (p-1)//2, (q-1)//2
        # The integer product congruence uses two separate direct cubic expansions.
        for twist, expected in [(1, n), (-1, n), (2, p)]:
            supplied = sextic(a, twist, 1, n)*sextic(b, twist, 1, n) % n
            self.assertEqual(gcd(n, supplied), expected)
        coeff = coefficients(p)
        self.assertEqual([sum(coeff[j::2]) % q for j in range(2)], [0, 0])
        self.assertEqual((n, ((n-1)//2), (n+1)//6), (3105671, 1552835, 517612))

    def test_gap_criterion_in_both_orders(self):
        values = gap_values(515)
        ordinary = [q for q in primes(7, 400) if q % 3 == 1]
        for p in primes(5, 200):
            if p % 3 != 2:
                continue
            coeff = coefficients(p)
            for q in ordinary:
                if p >= 2*q or q >= 2*p:
                    continue
                i = abs(q-p)//2
                self.assertEqual(evaluate(coeff, -1, q) == 0, values[i] % q == 0)
                if i < 13:
                    self.assertNotEqual(values[i] % q, 0)
        for p, q in ((3797, 3823), (191, 337), (2351, 1321)):
            self.assertEqual(values[abs(p-q)//2] % q, 0)
        self.assertEqual([sextic(1898, v, 1, 3823) != 0 for v in (-1, 1)], [False, True])


if __name__ == "__main__":
    unittest.main()
