import unittest
from itertools import product
from math import isqrt

from experiments.adjacent_prefix_levels import lattice_counts, root_scan, study


class AdjacentPrefixLevelTests(unittest.TestCase):
    def test_four_ball_uses_signed_ordered_nonzero_points(self):
        limit = 12
        wedge, ball = lattice_counts(limit)[:2]
        shell = [0] * (limit+1)
        line = range(-isqrt(limit), isqrt(limit)+1)
        for coords in product(line, repeat=4):
            degree = sum(x*x for x in coords)
            if 0 < degree <= limit:
                shell[degree] += 1
        self.assertEqual(ball, [sum(shell[:n+1]) for n in range(limit+1)])
        self.assertEqual((ball[4], wedge[12]), (88, 2))

    def test_all_common_rows_include_composite_divisors_and_exclude_the_diagonal(self):
        for n in range(4, 151):
            for bits in (2, 3, 4):
                low = 1 << (bits-1)
                expected = [x for x in range(low, min(2*low, isqrt(n-1)+1)) if n % x == 0]
                self.assertEqual(root_scan(n, bits)[0], expected)

    def test_both_mod_eight_branches_at_the_same_public_residue(self):
        rows = study(493)['controls']
        self.assertEqual([r['n'] % 8 for r in rows], [5, 5])
        self.assertEqual([r['wedge_counts'] for r in rows], [[154, 154], [175, 177]])
        self.assertEqual(rows[1]['strict_representations'], [[3, 22], [13, 18]])
        self.assertEqual([r['returned_coordinates'] for r in rows], [[19], [17]])
