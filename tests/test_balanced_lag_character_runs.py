"""Check both ways to obtain the runs of quadratic signs used in the lag theorem."""

from math import factorial
import unittest

from test_dedekind_lag_counts import direct_lags, legendre


def least_nonresidue(p):
    return next(u for u in range(2, p) if legendre(u, p) == -1)


class BalancedLagCharacterRunTests(unittest.TestCase):
    def assert_affine_runs(self, p, positive_start, negative_start, length):
        # Decide quadratic residuosity independently by enumerating the actual squares.
        squares = {i*i % p for i in range(1, p)}
        for step in range(1, p):
            for seed in range(1, p):
                start = positive_start if (step in squares) == (seed in squares) else negative_start
                translated = [step*(start+i) % p for i in range(length)]
                self.assertNotIn(0, translated)
                self.assertTrue(all((v in squares) == (seed in squares) for v in translated))

    def test_short_least_nonresidue_flips_a_subsequence(self):
        p, length, start = 43, 3, 13
        u = least_nonresidue(p)
        self.assertEqual(u, 2)
        self.assertLessEqual(u, factorial(length))
        self.assertEqual([legendre(v, p) for v in range(start, start + (length-1)*u + 1)], [1]*5)
        flipped = [(start+i*u)*pow(u, -1, p) % p for i in range(length)]
        self.assertEqual(flipped, [28, 29, 30])
        self.assert_affine_runs(p, start, flipped[0], length)

    def test_long_least_nonresidue_builds_a_run_from_small_residues(self):
        p, length = 71, 3
        u, bound = least_nonresidue(p), factorial(length)
        self.assertEqual(u, 7)
        self.assertGreater(u, bound)
        quotients = [u-bound//j for j in range(1, length+1)]
        self.assertEqual(quotients, [1, 4, 5])
        self.assertEqual([legendre(t, p) for t in quotients], [1]*3)
        negatives = [j*t*pow(u, -1, p) % p for j, t in enumerate(quotients, 1)]
        self.assertEqual(negatives, [61, 62, 63])
        self.assert_affine_runs(p, 1, negatives[0], length)

    def test_both_branches_on_the_factors_of_one_product(self):
        p, q = 71, 79
        self.assertEqual((least_nonresidue(p), least_nonresidue(q)), (7, 3))
        self.assertEqual([legendre(p*p+4, q), legendre(q*q+4, p)], [-1, -1])
        hits, _ = direct_lags(p*q)
        self.assertEqual((min(hits), hits[2*p]), (142, 136))


if __name__ == "__main__":
    unittest.main()
