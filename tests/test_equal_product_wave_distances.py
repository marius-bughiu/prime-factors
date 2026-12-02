import unittest
from fractions import Fraction
from itertools import combinations
from math import gcd

from experiments.equal_product_wave_distances import (
    census,
    conditioned_signs,
    finite_base_family,
    row_distance,
)


class EqualProductWaveDistances(unittest.TestCase):
    def test_packed_distance_against_floor_cells(self):
        for n in range(2, 90):
            pairs = [(a, n // a) for a in range(1, n + 1) if n % a == 0 and a <= n // a]
            for (a, b), (c, e) in combinations(pairs, 2):
                count = sum(
                    sum(k * s // n for s in (a, b, c, e)) % 2 for k in range(2 * n)
                )
                self.assertEqual(row_distance((a, b), (c, e)), Fraction(count, 2 * n))

    def test_ratio_three_and_finite_prime_readings(self):
        for u, v in combinations(range(1, 21), 2):
            if gcd(u, v) != 1:
                continue
            sign = (0, 1, -1)[u * v % 3]
            expected = Fraction(4 * (u * v - sign), 9 * u * v)
            self.assertEqual(row_distance((u, 3 * v), (3 * u, v)), expected)
            self.assertGreaterEqual(expected, Fraction(1, 3))
            self.assertEqual(expected == Fraction(1, 3), (u, v) == (1, 4))
        for prime in (29, 101, 257, 1009):
            u, v = 1, 4
            q = 3 * u * v
            discrepant = {
                k for k in range(q)
                if (u <= k % (3 * u) < 2 * u) != (v <= k % (3 * v) < 2 * v)
            }
            def differs(j):
                return (j * u % prime + j * 3 * v % prime) % 2 != (
                    j * 3 * u % prime + j * v % prime
                ) % 2
            half = sum(differs(j) for j in range(1, prime // 2 + 1))
            self.assertEqual(2 * half, sum(q * j // prime in discrepant for j in range(prime)))
            self.assertLessEqual(abs(2 * half * q - prime * len(discrepant)), q * len(discrepant))

    def test_general_crt_completion_and_reflection(self):
        for h, k in ((1, 3), (2, 5), (3, 5)):
            m = 2 * h * k
            base = [(-1) ** (q // k + q // h) for q in range(m)]
            total = sum(base)
            for u, v in ((1, m + 1), (2, 7), (3, m - 1), (m + 1, m + 2)):
                self.assertEqual(gcd(u, v), 1)
                a, b = conditioned_signs(base, u), conditioned_signs(base, v)
                correlation = Fraction(sum(x * y for x, y in zip(a, b)), m * u * v)
                self.assertEqual((1 - correlation) / 2, row_distance((h * u, k * v), (h * v, k * u)))
                mu_squared = Fraction(total, m) ** 2
                du = min(u % m, -u % m)
                dv = min(v % m, -v % m)
                self.assertLessEqual(abs(correlation - mu_squared), (1 - mu_squared) * Fraction(du * dv, u * v))
                arcs = h + k - 2
                self.assertLessEqual(max(b) - min(b), 2 * arcs)
                self.assertLessEqual(abs(correlation - mu_squared), (1 - mu_squared) * Fraction(arcs, max(u, v)))
                if (u, v) == (1, m + 1):
                    self.assertEqual(correlation, mu_squared + (1 - mu_squared) / (m + 1))

    def test_fixed_base_family_minima_and_small_census(self):
        self.assertEqual(census(1800), (13802, Fraction(1, 3), [((1, 12), (3, 4))], Fraction(8, 21)))
        expected = {
            (1, 2): (9, Fraction(2, 5)), (1, 3): (21, Fraction(1, 3)),
            (2, 3): (45, Fraction(8, 21)), (1, 4): (41, Fraction(1, 3)),
            (3, 4): (229, Fraction(11, 27)), (1, 5): (179, Fraction(2, 5)),
            (2, 5): (199, Fraction(2, 5)), (3, 5): (277, Fraction(2, 5)),
            (4, 5): (541, Fraction(23, 55)), (1, 6): (199, Fraction(2, 5)),
            (5, 6): (963, Fraction(82, 195)),
        }
        for base, result in expected.items():
            _, tested, optimum, attainers = finite_base_family(*base)
            self.assertEqual((tested, optimum), result)
            h, k = base
            for u, v in attainers:
                self.assertEqual(optimum, row_distance((h * u, k * v), (h * v, k * u)))


if __name__ == "__main__":
    unittest.main()
