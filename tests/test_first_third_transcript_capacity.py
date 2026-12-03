"""Count entire observation alphabets on small prime grids, independently."""

import unittest


class FirstThirdTranscriptCapacityTests(unittest.TestCase):
    def test_entire_alphabets_at_three_small_widths(self):
        expected = {31: {(8, 8)}, 59: {(15, 15)}, 61: {(15, 15), (16, 16)}}
        for width, sizes in expected.items():
            observed_sizes = set()
            for product in range(1, width):
                complete = set()
                for a in range(1, width):
                    b = product * pow(a, -1, width) % width
                    complete.add(tuple(
                        ((site * a % width) + (site * b % width)) % 2
                        for site in range(1, (width + 1) // 2)
                    ))
                initial = {word[: (width + 2) // 3] for word in complete}
                observed_sizes.add((len(initial), len(complete)))
                self.assertLessEqual(4 * len(complete), width - 1 + 4)
            self.assertEqual(observed_sizes, sizes)

    def test_storage_upper_and_lower_agree_at_binary_boundary(self):
        slack = 2 * 26**4 * (26**4 - 1)
        for width, bits in [(2**127 - 1, 125), (1813 * 2**500 + 1, 509), (2**521 - 1, 519)]:
            # Lower is the ceiling after removing every possibly ambiguous ending.
            # Upper is the floor from complete-word capacity, before binary encoding.
            lower_words = (width - 1 - slack + 3) // 4
            upper_words = (width - 1 + 4) // 4
            self.assertLessEqual(lower_words, upper_words)
            self.assertEqual((lower_words - 1).bit_length(), bits)
            self.assertEqual((upper_words - 1).bit_length(), bits)
