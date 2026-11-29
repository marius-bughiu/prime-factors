from collections import Counter
from math import isqrt
import unittest

from experiments import grouped_circle_count as circle
from experiments.grouped_reciprocal_prefix import ceil_cuberoot, runs
from experiments.modular_hyperbola import Work


class GroupedCircleTests(unittest.TestCase):
    def test_complete_small_disk(self):
        # Bin each ordered positive a<b explicitly, independent of roots and characters.
        limit = 4096
        shell = [0] * (limit + 1)
        for a in range(1, isqrt(limit) + 1):
            for b in range(a + 1, isqrt(limit) + 1):
                n = a*a + b*b
                if n <= limit:
                    shell[n] += 1
        count = 0
        for d, added in enumerate(shell):
            count += added
            self.assertEqual(circle.grouped(d, scalar_block=1)[0], count, d)
            self.assertEqual(circle.wedge_rows(d), count, d)
            self.assertEqual(circle.wedge_columns(d), count, d)

    def test_four_affine_totals_separately(self):
        # Check every run of three complete dyadic schedules, including clipped final blocks.
        runs_checked = states = 0
        for d in (10000, 32771, 16777199):
            end = isqrt(d)
            width = 2
            c = ceil_cuberoot(d, Counter())
            while width * c <= end:
                stop = min(end, 2 * width * c - 1)
                for a in range(width * c, stop + 1, width):
                    for l, r, k, p, q in runs(d, a, min(a + width - 1, stop), width, Counter()):
                        euclid = Work()
                        got = circle.run_terms(l, r, k, p, q, euclid)
                        ys = [d // x for x in range(l, r + 1)]
                        self.assertEqual(got, (
                            sum(y for x, y in enumerate(ys, l) if x % 4 == 1),
                            sum(y for x, y in enumerate(ys, l) if x % 4 == 3),
                            sum((y + 3) // 4 for y in ys),
                            sum((y + 1) // 4 for y in ys)))
                        runs_checked += 1
                        states += euclid.euclidean_steps
                width *= 2
        self.assertGreater(runs_checked, 500)
        self.assertGreater(states, runs_checked)

    def test_character_prefix_boundaries_and_coverage(self):
        s = 0
        for x in range(200):
            s += circle.CHI[x % 4]
            self.assertEqual(circle.character_prefix(x), s)
        for base in (64**2, 65**2, 2*65**2, 2**20):
            for delta in (-1, 0, 1):
                for scalar_limit in (1, 7, 16):
                    d = base + delta
                    value, cost = circle.grouped(d, scalar_limit)
                    self.assertEqual(value, circle.wedge_rows(d))
                    self.assertEqual(value, circle.wedge_columns(d))
                    self.assertEqual(cost['scalar_rows'] + cost['grouped_rows'], isqrt(d))
                    self.assertEqual(cost['floor_sum_calls'], 4 * cost['runs'])
        for d, block in ((-1, 1), (7, 0)):
            with self.assertRaises(ValueError):
                circle.grouped(d, block)


if __name__ == '__main__':
    unittest.main()
