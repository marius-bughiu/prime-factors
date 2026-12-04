"""Enumerate the field orbits, including nonsplit traces, and test the public menu."""
from math import gcd
import unittest

from experiments.gap_coverage import primes_through
from tests.test_chebyshev_orbit_shape_realization import orbit
from tests.test_orbit_comparison_schedule import all_pairs, schedule


class ChebyshevTailBoundTests(unittest.TestCase):
    def test_exact_tails_at_each_odd_prime(self):
        tested = 0
        for p in primes_through(257)[1:]:
            observed, ending_at_fixed_point = set(), set()
            for x in range(p):
                _, tail, period = orbit(x, p)
                observed.add(tail)
                if period == 1:
                    ending_at_fixed_point.add(tail)
                tested += 1
            predicted = {mu for mu in range((p+1).bit_length())
                         if (p-1) % (1 << mu) == 0 or (p+1) % (1 << mu) == 0}
            self.assertEqual(observed, predicted, p)
            self.assertEqual(ending_at_fixed_point, predicted, p)
        self.assertEqual(tested, 6336)

    def test_a_nonsplit_trace_attains_the_width_bound(self):
        p, seed = 127, 3
        self.assertTrue(all((z*z-seed*z+1) % p for z in range(p)))
        path, tail, period = orbit(seed, p)
        self.assertEqual((path, tail, period), ([3, 7, 47, 48, 16, 0, 125, 2], 7, 1))
        self.assertEqual(tail, (p+1).bit_length()-1)

    def test_public_width_schedule_against_all_pairs(self):
        n = 73*127
        small = schedule(12, 7)
        full = all_pairs(12)
        self.assertEqual((len(small), len(full)), (37, 78))
        with_split = 0
        for seed in range(n):
            values = [seed]
            for _ in range(12):
                values.append((values[-1]**2-2) % n)
            ordinary = any(1 < gcd(values[j]-values[i], n) < n for i, j in full)
            retained = any(1 < gcd(values[j]-values[i], n) < n for i, j in small)
            self.assertEqual(retained, ordinary, seed)
            with_split += retained
        self.assertEqual(with_split, 9212)
        self.assertEqual(orbit(3, 73)[1:], (1, 18))
        self.assertEqual(orbit(3, 127)[1:], (7, 1))
        self.assertIn((7, 12), small)
        values = [3]
        for _ in range(12):
            values.append((values[-1]**2-2) % n)
        self.assertEqual(gcd(values[12]-values[7], n), 127)


if __name__ == '__main__':
    unittest.main()
