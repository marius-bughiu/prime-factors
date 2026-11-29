import unittest
from collections import Counter
from math import isqrt

from experiments import grouped_reciprocal_prefix as prefix


class GroupedReciprocalPrefixTests(unittest.TestCase):
    def test_signed_floor_moments(self):
        for n in range(14):
            for m in range(1, 9):
                for a in range(-9, 10, 4):
                    for b in range(-10, 11, 5):
                        values = [(a * i + b) // m for i in range(n)]
                        expected = (sum(values), sum(i * y for i, y in enumerate(values)),
                                    sum(y * y for y in values))
                        self.assertEqual(prefix.floor_moments(n, m, a, b, Counter()),
                                         expected, (n, m, a, b))

    def test_level_runs_and_endpoints(self):
        for d in (728, 729, 4095, 4096, 32881, 65535, 65536, 2**20 - 1):
            c = prefix.ceil_cuberoot(d, Counter())
            last = isqrt(d)
            width = 1
            while width * c <= last:
                stop = min(2 * width * c - 1, last)
                for a in range(width * c, stop + 1, width):
                    b = min(a + width - 1, stop)
                    next_x = a
                    for left, right, k, p, q in prefix.runs(d, a, b, width, Counter()):
                        self.assertEqual(left, next_x)
                        self.assertLessEqual(left, right)
                        for x in range(left, right + 1):
                            self.assertEqual(k, p * x + q * d // x)
                            self.assertEqual((k - p * x) // q, d // x)
                        next_x = right + 1
                    self.assertEqual(next_x, b + 1)
                width *= 2

    def test_weighted_prefix_against_ordered_pairs(self):
        # Adding a degree d introduces one row for each ordered pair x*y=d, x,y≥2.
        running = 0
        for d in range(257):
            running += sum(x for x in range(2, d) if d % x == 0)
            self.assertEqual(prefix.direct_doubled_row(d), running)
            for modulus in (None, 1, 7, 8):
                got, _ = prefix.grouped(d, modulus, scalar_block=1)
                expected = running if modulus is None else running % modulus
                self.assertEqual(got, expected, d)
                for batch in (1, 3, 4096):
                    self.assertEqual(prefix.direct(d, modulus, batch), expected, (d, modulus, batch))

    def test_generic_and_fused_moments(self):
        for d in (4095, 4096, 4097, 32881, 65536):
            generic, generic_work = prefix.grouped(d, existing=True, scalar_block=1)
            fused, fused_work = prefix.grouped(d, scalar_block=1)
            self.assertEqual(generic, fused)
            self.assertGreater(generic_work['generic_states'], 0)
            self.assertGreater(fused_work['fused_states'], 0)

    def test_invalid_inputs(self):
        for d, m, scalar_block in ((-1, None, 16), (0, 0, 16), (0, -1, 16), (20, 7, 0)):
            with self.assertRaises(ValueError):
                prefix.grouped(d, m, scalar_block=scalar_block)


if __name__ == '__main__':
    unittest.main()
