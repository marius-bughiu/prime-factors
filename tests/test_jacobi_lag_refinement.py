"""Reconstruct proper signed lag slopes and check changes of denominator."""

import unittest
from fractions import Fraction
from itertools import accumulate
from math import gcd

from experiments.projective_word_moments import jacobi


def complete_quarter(width, early):
    """Use only the supplied proper quarter and the two linear relations."""
    middle = width//2

    def proper(j):
        if j == middle:
            return 0
        if j > middle:
            return -proper(width-j)
        if 2*j <= middle:
            return early[j-1]
        if 3*j == width:
            return Fraction(early[middle-j-1], 2)
        return early[middle-j-1] - proper(width-2*j)

    return [proper(j) for j in range(1, width)]


class JacobiLagRefinementTest(unittest.TestCase):
    def test_from_signed_prefixes(self):
        n = 221
        prefix = list(accumulate(jacobi(j, n) for j in range(n)))
        energies = [sum((prefix[(x+h) % n] - sx)**2 for x, sx in enumerate(prefix))
                    for h in range(n)]

        def reading(d, j):
            h = j*n//d % n
            return energies[(h+1) % n] - energies[h]

        for d in (1, 2, 3, 5, 6, 13, 30):
            for k in (1, 2, 3, 5, 8):
                for j in range(2*d):
                    self.assertEqual(sum(reading(d*k, j+a*d) for a in range(k)), reading(d, j))
        self.assertEqual(sum(reading(13, a) for a in range(13)), 0)
        self.assertEqual(reading(1, 0), 192)
        for width in range(2, 129, 2):
            if gcd(width, n) == 1:
                word = [reading(width, j) for j in range(1, width)]
                self.assertEqual(complete_quarter(width, word[:width//4]), word)
        self.assertEqual([reading(30, j) for j in range(1, 8)], [206, 194, 176, 164, 144, 134, 114])
        self.assertEqual([reading(30, j) for j in (10, 11, 12, 13, 14, 15)], [72, 62, 42, 30, 12, 0])

    def test_free_abstract_coordinates_and_half(self):
        width = 30
        for i in range(width//4):
            early = [int(i == j) for j in range(width//4)]
            word = complete_quarter(width, early)
            self.assertEqual(word[:width//4], early)
            for j in range(1, width//2):
                self.assertEqual(word[j-1] + word[width-2*j-1], word[width//2-j-1])
            self.assertEqual(word[9], Fraction(early[4], 2))
