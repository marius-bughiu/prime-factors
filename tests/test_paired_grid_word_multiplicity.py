"""Exhaustive residue-word controls at the classroom widths 7 and 11."""

import math
import unittest
from collections import defaultdict
from experiments.projective_word_moments import jacobi


def word(width, first, second):
    return tuple(
        (site * first % width + site * second % width) % 2
        for site in range(1, (width + 2) // 3 + 1)
    )


def local_classes(width, product):
    classes = defaultdict(set)
    for first in range(1, width):
        second = product * pow(first, -1, width) % width
        classes[word(width, first, second)].add(first)
    return classes


class PairedGridWordMultiplicityTests(unittest.TestCase):
    def test_two_measured_words_leave_two_integer_sums(self):
        number = 563539
        widths = (13, 257)
        endpoints = {d: [j * number // d for j in range(1, (d + 2) // 3 + 1)] for d in widths}
        wanted = set().union(*endpoints.values())
        readings = {}
        parity = 0
        for x in range(1, max(wanted) + 1):
            parity = (parity + jacobi(x, number)) % 2
            if x in wanted:
                readings[x] = parity
        self.assertEqual(max(wanted), 216745)
        signed = []
        for d in widths:
            measured = tuple((readings[x] - j * (number % (2 * d)) // d - j // d) % 2
                             for j, x in enumerate(endpoints[d], 1))
            matching = local_classes(d, number % d)[measured]
            signed.append({(a + number * pow(a, -1, d)) % d for a in matching})
        self.assertEqual(signed, [{5, 8}, {26, 231}])
        sums = [s for s in range((math.prod(widths) + 1) // 2)
                if all(s % d in residues for d, residues in zip(widths, signed))]
        self.assertEqual(sums, [1516, 1568])
        maximum_prime = 2**10 - 1
        self.assertTrue(all(s*s >= 4*number and s <= maximum_prime + number // maximum_prime
                            and s % 4 == (number + 1) % 4 for s in sums))
        solutions = []
        for s in sums:
            gap = math.isqrt(s*s - 4*number)
            if s*s == 4*number + gap*gap:
                solutions.append(((s - gap) // 2, (s + gap) // 2))
        self.assertEqual(solutions, [(653, 863)])

    def test_all_products_and_all_joint_words(self):
        # Compute joint words directly on the product ring. Compare every fiber
        # with two separately enumerated one-width word populations.
        modulus = 77
        units = [a for a in range(1, modulus) if math.gcd(a, modulus) == 1]
        for product in units:
            fibers = defaultdict(set)
            for first in units:
                second = product * pow(first, -1, modulus) % modulus
                key = word(7, first, second), word(11, first, second)
                fibers[key].add(first)
            left = local_classes(7, product)
            right = local_classes(11, product)
            self.assertEqual(len(fibers), len(left) * len(right))
            for (w, v), members in fibers.items():
                self.assertEqual(len(members), len(left[w]) * len(right[v]))
                self.assertEqual(len(members), 2 * sum(2 * a < modulus for a in members))

    def test_four_by_four_gives_eight_in_lower_half(self):
        lower = []
        for first in range(1, 39):
            if math.gcd(first, 77) == 1:
                second = 2 * pow(first, -1, 77) % 77
                if word(7, first, second) == (1, 0, 1) and word(11, first, second) == (1, 0, 1, 0):
                    lower.append(first)
        self.assertEqual(lower, [1, 2, 9, 12, 13, 20, 23, 34])
        signed_pairs = set()
        for x in lower:
            y = 2 * pow(x, -1, 77) % 77
            signed_pairs.add(tuple(sorted({x, 77 - x, y, 77 - y})))
        self.assertEqual(signed_pairs, {
            (1, 2, 75, 76), (9, 34, 43, 68), (12, 13, 64, 65), (20, 23, 54, 57),
        })
