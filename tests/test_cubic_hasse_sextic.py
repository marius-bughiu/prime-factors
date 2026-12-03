"""Public and prime-index central coefficients for translated cubics."""

from collections import Counter
from math import comb, gcd
import unittest


def central(f, h, t, modulus):
    """Expand f(X+t) by ordinary convolution, independent of the sextic formula."""
    coeff = [sum(f[j]*comb(j, k)*t**(j-k) for j in range(k, len(f)))
             for k in range(len(f))]
    result = [1]
    for _ in range(h):
        target = [0]*min(len(result)+len(coeff)-1, 2*h+1)
        for k, x in enumerate(result):
            for i, y in enumerate(coeff):
                if k+i < len(target):
                    target[k+i] = (target[k+i]+x*y) % modulus
        result = target
    return result[2*h] if 2*h < len(result) else 0


def sextic(half, b, t, modulus):
    return sum(comb(half, k)*comb(3*k, 2*half)*pow(b, half-k, modulus)*pow(t, 3*k-2*half, modulus)
               for k in range((2*half+2)//3, half+1)) % modulus


class CubicHasseSexticTests(unittest.TestCase):
    def test_generic_polynomial_and_product_congruence(self):
        for p, q in ((3, 5), (5, 7), (7, 11)):
            n = p*q
            for f in ([2], [1, -3, 2], [1, -1, 0, 1], [-2, 0, 0, 1], [1, 0, 3, 1]):
                for t in (0, 1, -2, 4):
                    self.assertEqual(central(f, (n-1)//2, t, n),
                                     central(f, (p-1)//2, t, n)*central(f, (q-1)//2, t, n) % n)
            for t in (0, 1, -2, 4):
                self.assertEqual(central([1, 0, 0, 1], (n-1)//2, t, n), sextic((n-1)//2, 1, t, n))

    def test_mixed_and_unshifted_cost(self):
        for p, q in ((5, 7), (11, 19), (17, 31), (29, 19)):
            n = p*q
            h = (n-1)//2
            sampled = [sextic(h, 1, t, n) for t in range(q)]
            self.assertEqual(sampled[0], 0)
            hits = sum(gcd(n, v) == p for v in sampled)
            self.assertGreaterEqual(3*hits, (2 if p < q else 1)*q)
            self.assertEqual(h-(2*h+2)//3+1, (n+1)//6)
            if n == 209:
                self.assertEqual((hits, sampled[1]), (15, 121))
                for t, v in enumerate(sampled):
                    self.assertEqual(v % q == 0, (t*t*(t**3+7)) % q == 0)
            if n == 527:
                self.assertEqual((hits, sampled[1]), (30, 289))
        for p, q in ((7, 13), (11, 17), (13, 19), (17, 23), (23, 31)):
            n = p*q
            v = sextic((n-1)//2, 1, 0, n)
            self.assertEqual(gcd(v, n), 1 if p % 3 == q % 3 == 1 else n)

    def test_unit_twists_at_209(self):
        p, q = 11, 19
        reduced = Counter()
        for b in range(1, q):
            hits = sum(t*t*(t**3+7*b) % q != 0 for t in range(q))
            reduced[hits] += 1
        self.assertEqual(reduced, {15: 6, 18: 12})
        self.assertEqual(sum(sextic((p*q-1)//2, b, 1, p*q) % q != 0
                             for b in range(1, q)), 17)
