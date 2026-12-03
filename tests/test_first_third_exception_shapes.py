"""Finite two-column Fourier weights and an authentic split first-third comparison."""

from collections import Counter
from fractions import Fraction
from itertools import product
import unittest


ODD = tuple(range(-25, 26, 2))
SCALE = 57147744431
AMPLITUDES = (72319272025, 22999812550, 12629671450, 7932871925, 5207543275,
              3438884100, 2230928700, 1392900355, 817550525, 436336450,
              200211550, 70438225, 13810511)


class FirstThirdShapes(unittest.TestCase):
    def test_all_two_column_rational_lines(self):
        mass = Counter()
        for i, j in product(ODD, repeat=2):
            if abs(i) != abs(j):
                mass[Fraction(i, j)] += AMPLITUDES[abs(i)//2] * AMPLITUDES[abs(j)//2]
        peak = max(mass.values())
        self.assertEqual({q for q, w in mass.items() if w == peak},
                         {Fraction(1, 3), Fraction(-1, 3), 3, -3})
        self.assertEqual(peak, 3604564691857532227000)
        self.assertLess(Fraction(peak, (2*SCALE)**2), Fraction(7, 25))

    def test_independent_relations_and_actual_prime_product_readings(self):
        d = 50021
        a, b, c, e = 1, 153, 3, 51
        left = Counter((i*a+k*c) % d for i, k in product(ODD, repeat=2))
        right = Counter((j*b+m*e) % d for j, m in product(ODD, repeat=2))
        self.assertEqual(set(left).intersection((-u) % d for u in right), {0})
        self.assertEqual(left[0]*right[0], 64)
        self.assertEqual(-3*a+b+c-3*e, 0)
        self.assertEqual(-9*a+b+3*c-3*e, 0)

        p, q, r, s = 4501891, 4301959, 1000423, 1100513
        self.assertEqual(tuple(x % d for x in (p, q, r, s)), (a, b, c, e))
        self.assertEqual((p*q % (2*d), r*s % (2*d)), (153, 153))

        def answer(p, q, j):
            return (j*p*q//d - j*p//d - j*q//d + j//d) % 2

        differing = [j for j in range(1, (d+2)//3+1) if answer(p,q,j) != answer(r,s,j)]
        self.assertEqual((differing[0], len(differing)), (327, 5560))
        self.assertEqual((327*p*q//d, 327*r*s//d), (126606681493, 7197376603))

    def test_absolute_ceiling_at_127_bit_width(self):
        raw = 2*26**4*(26**4-1)
        self.assertEqual(raw, 417653215200)
        self.assertLess(raw*2**88, 2**127-2)
