"""Small direct controls for first-third disagreement counts on a prime grid."""

import unittest
from math import gcd


def discrepancy(d, endings, j):
    return sum(j * x % d for x in endings) % 2


class ShiftAndZeroSumTests(unittest.TestCase):
    def test_all_common_dilations_at_1009(self):
        d = 1009
        stop = (d + 2) // 3
        word = [discrepancy(d, (1, 8, 2, 4), j) for j in range(d)]
        counts = [sum(word[h*j % d] for j in range(1, stop + 1)) for h in range(1, d)]
        self.assertEqual(min(counts), 106)
        self.assertEqual(counts[136], 169)
        self.assertGreaterEqual(min(counts), 82)

        # Check the earlier rational gap condition for this dilation separately.
        endings = [137 * x % d for x in (1, 8, 2, 4)]
        self.assertEqual(endings, [137, 87, 274, 548])
        for scale in range(1, d // 2 + 1):
            magnitudes = [min(scale * x % d, -scale * x % d) for x in endings]
            nums = [m // gcd(m, scale) for m in magnitudes]
            largest = max(nums)
            lower = max([3] + [n for n in nums if n < largest])
            self.assertFalse(lower < largest and 2*scale*largest < d
                             and 2*scale*largest*lower <= d*(largest-lower))

    def test_selected_measured_words(self):
        def word(n):
            # A Jacobi symbol contributes one modulo two precisely at a unit.
            parity = 0
            covered = 0
            values = []
            for j in range(1, 23):
                end = j*n//257
                parity ^= sum(gcd(i, n) == 1 for i in range(covered+1, end+1)) % 2
                values.append(parity)
                covered = end
            return values, covered

        a, first = word(1_664_099)
        b, second = word(3_261_611)
        self.assertEqual((first, second), (142452, 279204))
        self.assertEqual((a[:2], a[:21], a[-1], b[-1]), ([1, 0], b[:21], 0, 1))

    def test_zero_sum_classes_and_distinct_pairs(self):
        for d in (17, 31, 43, 61, 101):
            for x in range(2, d):
                y = (1 + 2 * pow(x-1, -1, d)) % d
                z = x*y % d
                if y == 0 or z == 0:
                    continue
                self.assertEqual(z, (x+y+1) % d)
                age = [sum(j * v % d for v in (x, y, 1, -z)) // d for j in range(d)]
                young = {j for j in range(d) if age[j] <= 1}
                self.assertTrue(all(age[(i+j) % d] <= 2 for i in young for j in young))
                self.assertEqual(age.count(1), age.count(3))
                self.assertGreaterEqual(age.count(2), age.count(1))
                bits = [discrepancy(d, (x, y, 1, z), j) for j in range(d)]
                self.assertEqual(bits, [int(k == 2) for k in age])
                self.assertGreaterEqual(3*sum(bits), d-1)
                self.assertTrue(any(bits[1:(d+2)//3+1]))


if __name__ == "__main__":
    unittest.main()
