"""Finite checks of the four-cell bounds and the fixed-trace sample space."""

import math
import unittest


def cells(a, b):
    return [math.gcd(a + i, b + j) for i in range(2) for j in range(2)]


def mass(a, b):
    return sum((g - 1) ** 2 for g in cells(a, b))


def direct_counts(p, q, trace):
    modulus = p * q
    passes = valid = 0
    for norm in range(modulus):
        disc = trace * trace - 4 * norm
        if math.gcd(norm, modulus) != 1 or math.gcd(disc, modulus) != 1:
            continue
        valid += 1
        sign_p = 1 if pow(disc, (p - 1) // 2, p) == 1 else -1
        sign_q = 1 if pow(disc, (q - 1) // 2, q) == 1 else -1
        previous, current = 0, 1
        for _ in range(1, modulus - sign_p * sign_q):
            previous, current = current, (trace * current - norm * previous) % modulus
        passes += current == 0
    return passes, valid


class LucasNeighborConcentrationTests(unittest.TestCase):
    def test_all_integer_pairs_in_bounded_band(self):
        for a in range(32, 351):
            for b in range(a + 1, 2 * a + 1):
                values = cells(a, b)
                for i, g in enumerate(values):
                    for other in values[i + 1:]:
                        self.assertEqual(math.gcd(g, other), 1)
                if b in (a + 1, 2 * a - 1, 2 * a):
                    continue
                score = sum((g - 1) ** 2 for g in values)
                self.assertLessEqual(4 * score, (a - 1) ** 2 + 84)
                if a >= 256:
                    self.assertLess(24 * score, (2 * a - 1) * (2 * b - 1))

    def test_attained_constant_and_small_endpoint(self):
        self.assertEqual(cells(165, 249), [3, 5, 83, 2])
        self.assertEqual(4 * mass(165, 249) - 164**2, 84)
        for p, q, expected in [(17, 19, (65, 255)), (17, 31, (53, 435))]:
            for trace in [1, 3]:
                self.assertEqual(direct_counts(p, q, trace), expected)
            self.assertEqual(mass(p // 2, q // 2), expected[0])

    def test_product_square_menu_certifies_one_input(self):
        def candidates(n, k):
            for u in range(1, k + 1):
                for v in range(u, 2 * u + 1):
                    for offset in (u + v, v - u):
                        yield 4 * u * v * n + offset**2

        def misses(n, k):
            return all(math.isqrt(x)**2 != x for x in candidates(n, k))

        p, q, k = 739, 839, 16
        self.assertEqual(p * q, 620021)
        self.assertEqual(len(list(candidates(620021, k))), 304)
        self.assertTrue(misses(620021, k))
        self.assertEqual((mass(p // 2, q // 2), (p - 2) * (q - 2)), (85, 616869))
        for a in range(2, 45):
            for b in range(a + 1, 2 * a):
                n = (2 * a + 1) * (2 * b + 1)
                for k in (1, 2, 4):
                    if misses(n, k):
                        self.assertLess((k + 1)**2 * mass(a, b), (2*a - 1) * (2*b - 1))
        self.assertFalse(misses(17 * 19, 1))
