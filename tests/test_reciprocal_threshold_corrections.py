import unittest
from collections import Counter
from math import gcd

from experiments import grouped_reciprocal_prefix as prefix


class ReciprocalThresholdCorrectionTests(unittest.TestCase):
    def test_strict_sublevel_excludes_exact_roots(self):
        work = Counter()
        self.assertEqual(prefix.strict_sublevel(36, 2, 12, 1, 1, 13, work), (5, 8))
        self.assertIsNone(prefix.strict_sublevel(36, 4, 4, 1, 1, 13, work))
        self.assertIsNone(prefix.strict_sublevel(36, 2, 12, 1, 1, 12, work))
        self.assertIsNone(prefix.strict_sublevel(36, 2, 12, 1, 1, 11, work))

    def test_inverse_including_nonunit_and_unit_denominator(self):
        for p in range(1, 50):
            for q in range(1, 30):
                g, step, inv = prefix.threshold_inverse(p, q, Counter())
                self.assertEqual(g, gcd(p, q))
                self.assertEqual(step, q // g)
                self.assertEqual(((p // g) * inv - 1) % step, 0)

    def test_lean_controls_and_signed_slope_presentations(self):
        for d, a, b, p, q, low, high, expected, misses in (
                (1200, 23, 30, 5, 3, 268, 271, 19290, 0),
                (1200, 25, 31, 6, 4, 339, 342, 13446, 1)):
            for sign in (1, -1):
                work = Counter()
                mass = prefix.threshold_block(d, a, b, sign * p, sign * q, low, high, work)
                self.assertEqual(2 * mass, expected)
                self.assertEqual(work['threshold_blocks'], 1)
                self.assertEqual(work['slope_setups'], 1)
                self.assertEqual(work['incompatible_thresholds'], misses)
                self.assertLessEqual(work['exterior_intervals'], 2 * (high - low))
                self.assertGreater(work['nonempty_progressions'], 0)
        with self.assertRaises(ValueError):
            prefix.threshold_block(1200, 23, 30, 5, -3, 268, 271, Counter())

    def test_signed_affine_base_and_general_threshold_range(self):
        # A low base exercises negative affine quotients. The telescoping
        # identity works even when a caller supplies more than four levels.
        for d in (0, 3, 17, 36):
            for p, q in ((1, 1), (7, 3), (8, 4)):
                a, b = 2, 6
                high = max(p * x + q * d // x for x in range(a, b + 1))
                work = Counter()
                mass = prefix.threshold_block(d, a, b, p, q, -1, high, work)
                self.assertEqual(mass, sum(prefix.direct_row(d, x) for x in range(a, b + 1)))
                self.assertLessEqual(work['exterior_intervals'], 2 * (high + 1))

    def test_progression_total_with_many_hits_and_no_hits(self):
        for p, q, c, a, b in ((5, 3, 270, 15, 100), (5, 3, 270, 1, 2),
                              (6, 4, 340, 1, 200), (4, 1, 321, 20, 100)):
            work = Counter()
            g, step, inv = prefix.threshold_inverse(p, q, work)
            residue = (c // g) * inv
            hits = [x for x in range(a, b + 1) if (c - p * x) % q == 0]
            self.assertEqual(prefix.lane_mass(a, b, p, q, c, step, residue, work),
                             sum(x + (c - p * x) // q for x in hits))
            self.assertEqual(work['progression_coordinates'], len(hits))

    def test_previous_convergent_is_a_signed_inverse(self):
        signs = set()
        for d in (32881, 2**24 - 5, 2**32 + 1):
            c = prefix.ceil_cuberoot(d, Counter())
            for width in (1, 2, 4, 8, 16):
                a = width * c
                if a * a > d:
                    continue
                p, q, parent_p, parent_q = prefix.block_slope(d, a, width, Counter())
                det = p * parent_q - q * parent_p
                signs.add(det)
                self.assertEqual(p * (det * parent_q) - q * (det * parent_p), 1)
        self.assertEqual(signs, {-1, 1})
        with self.assertRaises(ArithmeticError):
            prefix.threshold_block(1200, 23, 30, 5, 3, 268, 271, Counter(), predecessor=(0, 0))

    def test_scalar_and_all_grouped_engines(self):
        for d in (*range(96), 4095, 4096, 4097, 32881, 2**18 + 1):
            reference = prefix.direct(d)
            for modulus in (None, 1, 6, 31):
                expected = reference if modulus is None else reference % modulus
                for engine in ('runs', 'thresholds', 'convergent_thresholds'):
                    result, _ = prefix.grouped(d, modulus, scalar_block=1, engine=engine)
                    self.assertEqual(result, expected, (d, modulus, engine))
        with self.assertRaises(ValueError):
            prefix.grouped(10, engine='unknown')


if __name__ == '__main__':
    unittest.main()
