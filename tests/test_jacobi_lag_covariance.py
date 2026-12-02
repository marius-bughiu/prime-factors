"""Reproduce the one-third and central lag examples from signed symbols."""

from itertools import accumulate
from math import gcd
import unittest

from experiments.projective_word_moments import jacobi


class JacobiLagCovarianceTest(unittest.TestCase):
    def test_signed_lag_slopes(self):
        controls = [(91, 1784, 1808, 20), (55, 632, 656, 16), (77, 1264, 1288, 4)]
        for n, first, second, reading in controls:
            with self.subTest(n=n):
                prefix = list(accumulate(jacobi(j, n) for j in range(n)))
                energy = [sum((prefix[(x+h) % n] - sx)**2 for x, sx in enumerate(prefix))
                          for h in range(n)]
                h = n // 3
                self.assertEqual(energy[h:h+2], [first, second])
                slope = second - first
                self.assertEqual(abs(3*slope - (n+1 if n % 3 == 1 else n-1)), reading)
                totient = sum(gcd(x, n) == 1 for x in range(n))
                running = 0
                for u in range(n-1):
                    if u and (divisor := gcd(u, n)) > 1:
                        running += divisor
                    self.assertEqual(energy[u+1]-energy[u], totient+2*u-2*running)
                if n == 77:
                    self.assertEqual([energy[k] for k in (3, 36, 38, 39, 41)],
                                     [186, 1446, 1440, 1440, 1446])
