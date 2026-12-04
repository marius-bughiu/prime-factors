"""Public multiplier counts, zero signs, and early-exit work on an actual window."""
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod
import unittest

from experiments.gap_coverage import primes_through
from experiments.mixed_ratio_heights import jacobi


def character_table(r):
    squares = {x*x % r for x in range(1, r)}
    return [0] + [1 if x in squares else -1 for x in range(1, r)]


def passing_seed_classes(scale, count, r):
    """Use consecutive windows, separately including the automatic zero seed."""
    character = character_table(r)
    return {0} | {
        pow(scale*t, -1, r) for t in range(1, r)
        if all(character[(t-i) % r] == character[t] for i in range(1, count+1))
    }


class DivisorSignMultiplierRunTests(unittest.TestCase):
    def test_jacobi_to_runs_and_zero_seed(self):
        for r in (3, 5, 7, 11, 13, 17, 19, 23, 29):
            for count in range(1, min(5, r)):
                scale = 4*31*37*factorial(count)
                runs = passing_seed_classes(scale, count, r)
                passing = {
                    h % r for h in range(1, r+1)
                    if all(jacobi(r, scale*h*i-1) == 1 for i in range(1, count+1))
                }
                self.assertEqual(passing, runs)
                self.assertIn(0, passing)
                self.assertNotIn(pow(scale, -1, r), passing)
                for h in range(1, r+1):
                    for factor in (31, 37):
                        self.assertTrue(all(jacobi(factor, scale*h*i-1) == 1
                                            for i in range(1, count+1)))

    def test_expansion_coefficient_and_zero_contribution(self):
        for r in primes_through(43)[1:]:
            character = character_table(r)
            for k in range(1, min(r, 7)):
                forms = range(1, k+1)
                expansion = 0
                for m in range(k+1):
                    for subset in combinations(forms, m):
                        moment = sum(character[prod(1-i*z for i in subset) % r]
                                     for z in range(r))
                        if m:
                            self.assertLessEqual(moment**2, (m-1)**2*r)
                        expansion += moment
                rows = [[character[(1-i*z) % r] for i in forms] for z in range(r)]
                passed = sum(all(v == 1 for v in row) for row in rows)
                zero_weight_rows = sum(0 in row and -1 not in row for row in rows)
                self.assertEqual(expansion, 2**k*passed + 2**(k-1)*zero_weight_rows)
                coeff = sum(comb(k, m)*(m-1) for m in range(1, k+1))
                self.assertEqual(2*coeff, (k-2)*2**k + 2)
                self.assertLessEqual(max(0, 2**k*passed-r)**2, coeff**2*r)

    def test_generated_window_full_period_and_finite_multipliers(self):
        n = 10947763
        count = 12
        scale = 4*n*factorial(count)
        odds = range(2675, 3308, 2)
        primes = [r for r in primes_through(3307) if r in odds]
        factors = [r for r in primes if n % r == 0]
        self.assertEqual(factors, [2897])
        classes = {}
        for r in primes:
            if r in factors:
                continue
            char = character_table(r)
            classes[r] = passing_seed_classes(scale, count, r)
            self.assertEqual(classes[r], {h for h in range(r)
                             if all(char[(1-scale*h*i) % r] == 1 for i in range(1, count+1))})
        self.assertEqual(Counter(map(len, classes.values())), {1: 69, 3: 4, 5: 2, 7: 1, 9: 1})
        populations = Counter(sum(h % r in hits for r, hits in classes.items())
                              for h in range(1, 4097))
        self.assertEqual(populations, {0: 3979, 1: 117})

        for candidates, expected_calls, expected_hits in ((odds, 738, 8), (primes, 188, 1)):
            calls = hits = 0
            for candidate in candidates:
                for i in range(1, count+1):
                    calls += 1
                    if jacobi(candidate, scale*i-1) != 1:
                        break
                else:
                    hits += 1
            self.assertEqual((calls, hits), (expected_calls, expected_hits))


    def test_public_jacobi_signs_on_an_eight_bit_pair(self):
        n = 36503
        scale = 4*n*factorial(4)
        candidates = [r for r in primes_through(191) if r >= 144]
        counts = Counter()
        for h in range(1, 257):
            passing = [r for r in candidates
                       if all(jacobi(r, scale*h*i-1) == 1 for i in range(1, 5))]
            self.assertIn(173, passing)
            counts[len(passing)] += 1
        self.assertEqual(counts, {1: 168, 2: 68, 3: 15, 4: 3, 5: 2})


if __name__ == "__main__":
    unittest.main()
