"""Enumerate the two public chord-mass samplers on a selected 221 control."""

import unittest
from fractions import Fraction
from math import gcd


class JacobiChordQuadratureTest(unittest.TestCase):
    def test_population_and_rms_thresholds(self):
        n = 221
        hits = sum(gcd(gcd(x, y), n) != 1
                   for x in range(n) for y in range(n) if x or y)
        self.assertEqual(hits, 456)
        delta = Fraction(hits, n*n-1)
        self.assertEqual(delta, Fraction(19, 2035))
        folded = []
        optimal = []
        for x in range(1, n):
            g = gcd(x, n)
            if g == 1:
                folded.append(0)
                optimal.append(0)
            else:
                r = n//g
                folded.append(Fraction(r+1, n+1))
                optimal.append(Fraction(g*g+r*r-2, (n+1)*(g+r-2)))
        self.assertEqual(sum(folded)/(n-1), delta)
        self.assertEqual(sum(optimal)/(n-1), delta)
        self.assertEqual(set(optimal), {0, Fraction(19, 259)})
        self.assertEqual(sum(bool(v) for v in optimal), 28)
        threshold = Fraction(4*30+8, n*n-1)  # Actual S=13+17, used for evaluation.
        variances = [delta*(1-delta)] + [
            sum((v-delta)**2 for v in values)/(n-1) for values in (folded, optimal)]
        self.assertEqual([int(v/threshold**2)+1 for v in variances], [1347, 89, 88])
