"""Cross-check the ten exported inequalities against direct modular rows."""

import unittest
from itertools import product

from experiments.odd_prefix_polytope import constraints


def inside(inequalities, point):
    return all(sum(x*y for x, y in zip(row, point)) <= bound
               for row, bound in inequalities)


class OddPrefixPolytopeTest(unittest.TestCase):
    def test_complete_integer_fibers_on_small_boxes(self):
        for d, endings in [(5, (1, 3, 2, 4)), (7, (-3, 7, -1, 5)), (9, (6, 8, 1, 3))]:
            a, b, c, e = endings
            region = constraints(d, *endings, -3, 6)
            for j in range(-4, 8):
                direct = ((j*a % d + j*b % d) - (j*c % d + j*e % d)) % 2
                qa, qb, qc, qe = (j*x//d for x in endings)
                h = ((a+b-c-e)*j-qa-qb+qc+qe-1)//2
                center = (qa, qb, qc, h)
                for delta in product((-1, 0, 1), repeat=4):
                    candidate = tuple(x+y for x, y in zip(center, delta))
                    self.assertEqual(inside(region, (j, *candidate)),
                                     -3 <= j <= 6 and bool(direct) and candidate == center)

    def test_odd_width_required(self):
        for d in (-1, 0, 8):
            with self.assertRaises(ValueError):
                constraints(d, 1, 1, 1, 1, 1, 6)
