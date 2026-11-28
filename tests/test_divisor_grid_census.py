import unittest

from experiments import divisor_alias_interval as fourier
from experiments import divisor_grid_census as grid


def proper_divisors(v):
    return [d for d in range(2, v) if v % d == 0]


class DivisorGridCensusTests(unittest.TestCase):
    def test_minima_and_corrections_by_independent_factor_shapes(self):
        limit = 180
        tables, _ = grid.status_tables(limit)
        primes = {v for v in range(2, limit+1) if not proper_divisors(v)}
        smooth = {1}
        for p in (2, 3):
            for v in range(p, limit+1):
                if v % p == 0 and v//p in smooth:
                    smooth.add(v)
        allowed = smooth | {s*p for s in smooth for p in primes if s*p <= limit}
        for n in range(2, limit//4+1):
            for model, valid in (("prime", primes), ("smooth23", allowed)):
                for m in range(1, 3*n+2):
                    others = {v for v in range(2, 4*n+1) if v != n and (v-n) % m == 0}
                    if others <= valid:
                        break
                self.assertEqual(grid.min_period(n, model, tables)[0], m)
                expected = sum(sum(proper_divisors(v)) for v in others)
                self.assertEqual(grid.certify(n, m, model)[0], expected)
                self.assertEqual(grid.reference_correction(n, m), expected)
        for model in grid.MODELS:
            with self.assertRaisesRegex(ArithmeticError, "residual was composite"):
                grid.certify(35, 1, model)

    def test_grouped_readings_and_exact_only_mean(self):
        # Include a period of one, composite periods, nonunit row weights,
        # positive phase and a phase that cannot occur on some rows.
        for n, m, phase in ((15, 1, 0), (35, 5, 0), (35, 12, 3), (77, 25, 23)):
            centers, error, exact, work = grid.folded_centers(n, m, phase)
            ordered, bound, direct_work = fourier.grid_centers(n, m, phase)
            self.assertEqual((centers, error), (ordered, bound))
            expected = sum(sum(proper_divisors(v)) for v in range(2, 4*n+1)
                           if (v+phase) % m == 0)
            self.assertEqual(grid.direct_zero_bin(n, m, phase)[0], expected)
            self.assertEqual(exact, expected)
            self.assertGreater(work["groups_with_multiple_terms"], 0)
            self.assertLess(work["cosine_products"], direct_work["weighted_additions"])

    def test_third_control_and_complete_five_bit_census(self):
        tables, _ = grid.status_tables(364)
        third = grid.control(91, tables, grid.reference_tables(364))
        self.assertEqual(third["expected_factors"], ["7", "13"])
        self.assertEqual([(r["period"], r["intercept"], r["proposed_sum"]) for r in third["rows"]],
                         [(91, 466, 20), (60, 0, 20), (40, 208, 20)])
        census = grid.width_census(5)
        self.assertEqual((census["eligible_pairs"], census["strictly_shorter"]), (6, 6))
        self.assertEqual([r["periods_below_product"] for r in census["models"]], [4, 6])
