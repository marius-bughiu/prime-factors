import unittest

from scripts.factor import primes_through


class ThreeBitComplementObstruction(unittest.TestCase):
    def test_explicit_fermat_divisor(self):
        for width in (4, 8, 16, 32, 64, 128, 256, 512, 1024):
            # All gaps at small widths, and a fixed spread at larger widths.
            positions = range(1, width - 1) if width <= 64 else sorted({
                1, 2, 3, 5, width // 4, width // 2, width // 2 + 1, width - 3, width - 2,
            })
            for i in positions:
                for j in positions:
                    if i >= j:
                        continue
                    word = (1 << width) - 1 - (1 << i) - (1 << j)
                    two_part = (j - i) & -(j - i)
                    divisor = (1 << two_part) + 1
                    self.assertLess(1, divisor)
                    self.assertLess(divisor, word)
                    self.assertEqual(word % divisor, 0)

    def test_power_of_two_width_is_needed(self):
        primes = set(primes_through(8192))
        for p in (7159, 7933):
            self.assertIn(p, primes)
            self.assertEqual(bin(8192 - p).count("1"), 3)
