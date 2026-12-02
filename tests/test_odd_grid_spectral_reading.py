"""A complete finite Fourier example using the actual first 11 prefix parities."""

import unittest
from itertools import accumulate

from experiments.projective_word_moments import jacobi
from experiments.salie_reference import cosine_bounds


class OddGridSpectralReadingTest(unittest.TestCase):
    def test_mod_23_profile_from_1537(self):
        n = 1537
        width = 23
        cutoffs = [j * n // width for j in range(1, width // 2 + 1)]
        self.assertEqual(cutoffs[-1], 735)
        sums = list(accumulate((jacobi(i, n) for i in range(1, cutoffs[-1] + 1)), initial=0))
        bits = [sums[end] % 2 for end in cutoffs]
        self.assertEqual(bits, [1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1])

        remainder = n % (2 * width)
        word = [0] + [(bit - j * remainder // width) % 2 for j, bit in enumerate(bits, 1)]
        signs = []
        for t in range(width):
            site = 2 * t % width
            folded = min(site, (-site) % width)
            signs.append(1 if word[folded] == 0 else -1)
        self.assertEqual(signs[1:], signs[:0:-1])

        precision = 64
        scale = 1 << precision
        cosines = [cosine_bounds(k, width, precision) for k in range(width // 2 + 1)]
        threshold = 81 * width * scale
        large = []
        for k in range(width):
            lower = upper = 0
            for t, sign in enumerate(signs):
                position = t * k % width
                low, high = cosines[min(position, (-position) % width)]
                lower += low if sign == 1 else -high
                upper += high if sign == 1 else -low
            if 256 * lower >= threshold or 256 * upper <= -threshold:
                large.append(k)
            else:
                self.assertLess(256 * max(abs(lower), abs(upper)), threshold)
        self.assertEqual(large, [1, 10, 13, 22])

        first_endings = {
            x for x in range(width) for k in large for constant in (n, -n)
            if (x * x - k * x + constant) % width == 0
        }
        self.assertEqual(first_endings, {6, 7, 16, 17})
        p, q = 29, 53
        self.assertEqual(p * q, n)
        self.assertEqual(first_endings, {v % width for v in (p, q, -p, -q)})
        self.assertIn((p + q) % width, large)
        self.assertIn((p - q) % width, large)
