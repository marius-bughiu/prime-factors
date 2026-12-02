"""Exact controls for power-of-two readings on a prime grid."""

import unittest
from itertools import product


def reading_word(d, k, a, b, first_site=2):
    word = 0
    for i in range(k):
        j = first_site << i
        word = 2 * word + ((j * a % d + j * b % d) % 2)
    return word


def frequencies(d, k):
    width = 2**k
    cells = [width * x // d for x in range(d)]
    counts = [[0] * width for _ in range(d)]
    for x, y in product(range(1, d), repeat=2):
        counts[x*y % d][cells[x] ^ cells[y]] += 1
    return counts[1:]


class OddPrefixBinaryBoxPopulationTests(unittest.TestCase):
    def test_digits_and_rescaling(self):
        for d in (3, 5, 11, 13, 37):
            for k in range(7):
                width = 2**k
                half = pow(2, -1, d)
                for x, y in product(range(1, d), repeat=2):
                    self.assertEqual(reading_word(d, k, x, y), (width*x//d) ^ (width*y//d))
                    self.assertEqual(
                        reading_word(d, k, x, y, first_site=1),
                        (width*(half*x % d)//d) ^ (width*(half*y % d)//d),
                    )

    def test_all_translated_squares(self):
        for d in (7, 11, 13, 17):
            h = d-1
            for r in range(1, d):
                pairs = [(x, r*pow(x, -1, d) % d) for x in range(1, d)]
                # E is the exact largest square discrepancy, in units of 1/d.
                e = max(
                    abs(d*sum(a <= x < a+s and b <= y < b+s for x, y in pairs)-s*s)
                    for s in range(1, d) for a in range(d+2-s) for b in range(d+2-s)
                )
                for k in range(1, d.bit_length()):
                    width = 2**k
                    counts = [0] * width
                    for a, b in pairs:
                        counts[reading_word(d, k, a, b)] += 1
                    cap = width*e + 4*d
                    self.assertTrue(all(d*abs(width*f-h) <= width*cap for f in counts))
                    collision = sum(f*f for f in counts)
                    self.assertEqual(
                        width*width*collision - width*h*h, sum((width*f-h)**2 for f in counts)
                    )
                    self.assertLessEqual((width*collision-h*h)*d*d, width*width*cap*cap)

    def test_all_word_and_collision_counts(self):
        for d, k, expected in (
            (13, 2, (0, 8, 48, 80)),
            (37, 3, (0, 16, 208, 360)),
            (257, 3, (8, 60, 8296, 9720)),
            (1009, 4, (16, 116, 63936, 73312)),
        ):
            with self.subTest(d=d, k=k):
                rows = frequencies(d, k)
                masses = [sum(f*f for f in row) for row in rows]
                self.assertEqual(
                    (min(map(min, rows)), max(map(max, rows)), min(masses), max(masses)), expected
                )


if __name__ == "__main__":
    unittest.main()
