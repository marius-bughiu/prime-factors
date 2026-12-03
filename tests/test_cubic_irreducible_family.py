"""Count actual cubics by arithmetic in the quotient by each polynomial."""

from collections import Counter
from math import gcd
import unittest


def extension_product(u, v, p, a, b):
    # The polynomial relation is x^3 = a*x^2 - b*x + 1.
    high = u[2] * v[2]
    third = u[1] * v[2] + u[2] * v[1] + a * high
    return ((u[0] * v[0] + third) % p,
            (u[0] * v[1] + u[1] * v[0] + high - b * third) % p,
            (u[0] * v[2] + u[1] * v[1] + u[2] * v[0] - b * high + a * third) % p)


def x_power(n, p, a, b):
    result, base = (1, 0, 0), (0, 1, 0)
    while n:
        if n % 2:
            result = extension_product(result, base, p, a, b)
        base = extension_product(base, base, p, a, b)
        n //= 2
    return result


def census(p, exponents):
    population = 0
    observations = {q: Counter() for q in exponents}
    for a in range(p):
        for b in range(p):
            if any(((x - a) * x * x + b * x - 1) % p == 0 for x in range(p)):
                continue
            population += 1
            roots = [(0, 1, 0), x_power(p, p, a, b), x_power(p * p, p, a, b)]
            for q in exponents:
                partner = x_power(q, p, a, b)
                if partner in roots:
                    observations[q][roots.index(partner)] += 1
    return population, observations


class CubicIrreducibleFamily(unittest.TestCase):
    def test_irreducible_cubics_and_all_three_branches(self):
        for p, exponents in [(2, (1, 2, 3)), (3, (2, 3, 5)), (5, (3, 5, 7)),
                             (7, (5, 7, 11)), (11, (7, 13)), (23, (19, 29, 37)),
                             (29, (31, 37, 53)), (107, (109,)), (109, (107,))]:
            population, observations = census(p, exponents)
            m = p * p + p + 1
            c = gcd(3, p - 1)
            self.assertEqual(3 * population, m - c)
            for q, bins in observations.items():
                with self.subTest(p=p, q=q):
                    degrees = (q - 1, abs(q - p), q + p + 1)
                    self.assertEqual([3 * bins[i] for i in range(3)],
                                     [gcd(m, h) - gcd(c, h) for h in degrees])
                    if q > p:
                        self.assertLessEqual(sum(bins.values()), q)
                    if q >= p + 2:
                        d = q - p
                        self.assertLessEqual(3 * sum(bins.values()), 2 * d * d - 2 * d + 3)
                    if q == p - 2 and p > 3:
                        self.assertEqual(sum(bins.values()), 4 * (p % 13 == 3) + 2 * (p % 7 == 4))
                    if q == p + 2 and p % 2:
                        self.assertEqual(sum(bins.values()), 2 if p % 7 == 2 else 0)
                    if (p, q) == (107, 109):
                        self.assertEqual((population, bins), (3852, {2: 2}))

    def test_selected_seventh_roots_at_107(self):
        for a, b in ((48, 58), (58, 48)):
            self.assertTrue(all(((x - a) * x * x + b * x - 1) % 107 for x in range(107)))
            self.assertEqual(x_power(7, 107, a, b), (1, 0, 0))
            self.assertEqual(x_power(109, 107, a, b), x_power(107 * 107, 107, a, b))


if __name__ == "__main__":
    unittest.main()
