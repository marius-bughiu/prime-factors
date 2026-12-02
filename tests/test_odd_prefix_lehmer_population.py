"""Finite controls for the fixed-product Lehmer/Hamming identity."""

import unittest
from itertools import product


def doubled_biases(d):
    # Enumerate ordinary products directly, without inverse computations.
    counts = [0] * d
    for a, b in product(range(1, d), repeat=2):
        counts[a * b % d] += (a + b) % 2
    return [2 * n - (d - 1) for n in counts]


def raw_distance(d, r, sites):
    # Build the actual word for each ordered first ending, then compare every pair.
    words = []
    for a in range(1, d):
        b = r * pow(a, -1, d) % d
        word = sum(((j * a % d + j * b % d) % 2) << i for i, j in enumerate(sites))
        words.append(word)
    return sum(bin(left ^ right).count("1") for left, right in product(words, repeat=2))


class OddPrefixLehmerPopulationTests(unittest.TestCase):
    def test_distance_matches_lehmer_energy(self):
        for d in (5, 7, 11, 13, 19, 31, 37):
            h = d - 1
            half = range(1, d // 2 + 1)
            biases = doubled_biases(d)
            energy = sum(b * b for b in biases[1:])
            for sites in ((), (1,), half, half[::2], range(1, (d + 2) // 3 + 1)):
                with self.subTest(d=d, sites=list(sites)):
                    deficits = []
                    for r in range(1, d):
                        shortfall = len(sites) * h * h - 2 * raw_distance(d, r, sites)
                        self.assertEqual(shortfall, sum(biases[j*j*r % d]**2 for j in sites))
                        self.assertLessEqual(shortfall, energy)
                        if d % 4 == 3:
                            self.assertLessEqual(2 * shortfall, energy)
                            if sites == half:
                                self.assertEqual(2 * shortfall, energy)
                        deficits.append(shortfall)
                    self.assertEqual(sum(deficits), len(sites) * energy)

    def test_first_third_table(self):
        for d, wanted in (
            (13, (352, 80, 256)),
            (19, (840, 220, 380)),
            (37, (3616, 464, 2240)),
            (103, (29784, 6860, 12780)),
            (1009, (3019392, 816912, 1223936)),
        ):
            with self.subTest(d=d):
                biases = doubled_biases(d)
                squares = [b*b for b in biases]
                cutoff = (d + 2) // 3
                deficits = [
                    sum(squares[j*j*r % d] for j in range(1, cutoff + 1))
                    for r in range(1, d)
                ]
                self.assertEqual((sum(squares[1:]), min(deficits), max(deficits)), wanted)
                self.assertEqual(sum(deficits), cutoff * sum(squares[1:]))


if __name__ == "__main__":
    unittest.main()
