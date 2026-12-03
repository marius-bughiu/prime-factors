"""Bounded controls from the multinomial definition of the integer coefficients."""

from itertools import combinations
from math import comb, gcd, isqrt
import unittest


def coefficient(n):
    # k factors contribute X², k contribute 3, and the remaining factors contribute 3X.
    return sum(comb(n, 2*k) * comb(2*k, k) * 3**(n-k) for k in range(n//2+1))


class TrinomialWindowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.values = [coefficient(n) for n in range(345)]

    def test_product_and_half_windows(self):
        values = self.values
        for p, q in combinations((3, 5, 7, 11, 13, 17, 19), 2):
            n = p*q
            h = (n-1)//2
            for j in range(p):
                self.assertEqual((values[n+j] - values[n]*values[j]) % n, 0)
                self.assertEqual(((-3)**j*values[n-1-j] - values[n-1]*values[j]) % n, 0)
            for t in range((p-1)//2+1):
                self.assertEqual((values[h+t] - (-3)**t*values[h-t]) % n, 0)
            if p > 3:
                self.assertEqual((values[h]*(values[h]-values[h+1])) % n, 0)
                if p % 3 == q % 3 == 1:
                    self.assertEqual(values[h] % n, values[h+1] % n)
                if p % 3 == q % 3 == 2:
                    self.assertEqual(values[h] % n, 0)

    def test_both_inert_product_at_2491(self):
        n = 2491
        h = (n-1)//2
        a, b = (coefficient(i) % n for i in (h, h+1))
        self.assertEqual((a, b), (0, 2149))
        self.assertEqual(gcd(b, n), 1)

    def test_prime_neighbor(self):
        for p in range(5, 300, 2):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            h = p//2
            index = (p-3)//3
            predicted = 3*(h+1) * (-1)**(h-1-index) * comb(h-1, index)
            self.assertEqual(self.values[h+1] % p, predicted % p)
            self.assertNotEqual(predicted % p, 0)
            expected_center = predicted if p % 3 == 1 else 0
            self.assertEqual(self.values[h] % p, expected_center % p)

    def test_scaled_central_anchors(self):
        for n in range(3, 150, 2):
            h = n//2
            previous, current = self.values[h] % n, self.values[h+1] % n
            denominator = 1
            for k in range(15):
                previous, current = current, (12*(k+1)*current + 3*(2*k+1)**2*previous) % n
                denominator = (2*k+3)*denominator % n
                self.assertEqual(current, denominator*self.values[h+k+2] % n)
                if gcd(denominator, n) == 1:
                    self.assertEqual(current * pow(denominator, -1, n) % n, self.values[h+k+2] % n)

    def test_boundary_and_anchors_at_35(self):
        values = self.values
        self.assertEqual([x % 35 for x in values[30:40]], [4, 2, 30, 24, 11, 20, 25, 20, 10, 10])
        self.assertEqual((values[40]-values[35]*values[5]) % 35, 28)
        self.assertEqual(((-3)**5*values[29]-values[34]*values[5]) % 35, 21)
        self.assertEqual((values[20]-(-3)**3*values[14]) % 35, 14)
        self.assertEqual((values[17] % 35, values[18] % 35), (25, 11))
