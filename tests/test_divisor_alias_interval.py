import unittest
from fractions import Fraction
from math import ceil, gcd

from experiments import divisor_alias_interval as alias


def proper_divisor_sum(n):
    return sum(d for d in range(2, n) if n % d == 0)


class DivisorAliasTests(unittest.TestCase):
    def test_integer_aliases_and_rounded_mean_independently(self):
        for n in range(5, 80):
            if gcd(n, 6) == 1:
                self.assertEqual(sum(proper_divisor_sum(k*n) for k in range(1, 5)),
                                 15*proper_divisor_sum(n)+5*n+11)
        for n, expected_factors, max_error in [(35, (5, 7), 9), (77, (7, 11), 10)]:
            samples, error, work = alias.observe(n)
            mean, center, candidate = alias.reconstruct(n, samples, alias.SAMPLE_BUDGET)
            exact_mean = sum(proper_divisor_sum(k*n) for k in range(1, 5))
            self.assertLessEqual(abs(mean-exact_mean), error)
            self.assertLess(error, max_error)
            self.assertEqual(work["weighted_additions"], work["ordered_terms"]*len(samples))
            self.assertTrue(all(s % 20 == 0 for s in samples))
            self.assertLessEqual(abs(center-candidate), Fraction(alias.SAMPLE_BUDGET, 15))
            self.assertEqual(alias.split_from_sum(n, candidate), expected_factors)

    def test_coherent_perturbation_and_wrong_sum(self):
        for n in alias.PRODUCTS:
            samples, error, _ = alias.observe(n)
            _, _, proposed = alias.reconstruct(n, samples, alias.SAMPLE_BUDGET)
            for shift in (-4, 4):
                self.assertLessEqual(ceil(error)+abs(shift), alias.SAMPLE_BUDGET)
                _, _, perturbed = alias.reconstruct(n, [s+shift for s in samples], alias.SAMPLE_BUDGET)
                self.assertEqual(perturbed, proposed)
            _, _, wrong = alias.reconstruct(n, [s+30 for s in samples], alias.SAMPLE_BUDGET)
            self.assertEqual(wrong, proposed+2)
            self.assertIsNone(alias.split_from_sum(n, wrong))

    def test_interval_requires_one_even_sum_and_aliases_require_coprimality(self):
        # A center of 13 with radius one allows both adjacent even integers.
        self.assertIsNone(alias.reconstruct(35, [381]*18, 15)[2])
        self.assertIsNone(alias.reconstruct(35, [381]*18, 0)[2])
        with self.assertRaises(ValueError):
            alias.observe(21)
        with self.assertRaises(ValueError):
            alias.reconstruct(35, [0]*17, 14)

    def test_machin_bound_and_independent_tangent_identity(self):
        verified = alias.verify_pi()
        low, high = Fraction(verified["pi_lower"]), Fraction(verified["pi_upper"])
        self.assertLess(alias.PI_LOW, low)
        self.assertLess(low, high)
        self.assertLess(high, alias.PI_HIGH)
        self.assertLess(high-low, Fraction(1, 10**8))
        # Direct Gaussian-integer multiplication checks the Machin angle independently.
        real, imag = 1, 0
        for x, y in [(5, 1)]*4 + [(239, -1)]:
            real, imag = real*x-imag*y, real*y+imag*x
        self.assertEqual(real, imag)
        self.assertGreater(real, 0)

    def test_phase_bins_means_and_self_conjugate_endpoint(self):
        for n, (period, shift) in alias.PHASE_GRIDS.items():
            row = alias.phase_control(n, period, shift)
            exact_indices = [k for k in range(2, 4*n+1) if (k+shift) % period == 0]
            self.assertEqual([k for k in exact_indices if k != n], row["off_target_prime_indices"])
            coeffs = {k: proper_divisor_sum(k) for k in range(2, 4*n+1)}
            expected = sum(coeffs[k] for k in exact_indices)
            self.assertEqual(expected, coeffs[n])
            nyquist = sum(((-1)**(shift+k))*v for k, v in coeffs.items())
            for r in row["runs"]:
                ss = r["observations"]
                self.assertEqual(ss[-1], r["rounding_multiple"]*round(Fraction(nyquist, r["rounding_multiple"])))
                independent_mean = Fraction(sum(ss[min(j, period-j)] for j in range(period)), period)
                self.assertEqual(str(independent_mean), r["observed_mean"])
                self.assertLessEqual(abs(independent_mean-expected), Fraction(r["sample_error_upper_milli"], 1000))
            fine, coarse = row["runs"]
            self.assertEqual(fine["mean_only_even_count"], 1)
            self.assertEqual(fine["proposed_sum"], expected)
            self.assertEqual(coarse["mean_only_even_count"], 14)
            self.assertIsNone(coarse["proposed_sum"])
        with self.assertRaisesRegex(ValueError, "must contain"):
            alias.phase_control(35, 24, 11)
        with self.assertRaisesRegex(ValueError, "off-target"):
            alias.phase_control(35, 12, 1)
