"""Product-only doubling and direct row gcds across balanced and unequal prime sizes."""
from math import comb, gcd, isqrt
import unittest


def observations(n, budget, column):
    return [gcd(comb(row, column), n) for scale in range(1, budget+1)
            for row in (scale*n-1, scale*n+column)]


def public_search(n, budget):
    def ask(column):
        calls.append(column)
        return any(value > 1 for value in observations(n, budget, column))
    calls = []
    lower, upper = 0, 1
    while not ask(upper):
        lower, upper = upper, 2*upper
    bracket = (lower, upper)
    while upper - lower > 1:
        middle = (upper + lower)//2
        if ask(middle):
            upper = middle
        else:
            lower = middle
    return upper, gcd(upper, n), bracket, calls


class PascalDoublingTests(unittest.TestCase):
    def test_all_ratios_on_direct_binomial_rows(self):
        for p in (2, 3, 5, 7, 11, 13):
            for q in (3, 5, 7, 11, 13, 17, 29, 47, 73, 101, 193):
                if q <= p:
                    continue
                for budget in range(1, min(p, 5)):
                    n = p*q
                    first, factor, (lower, upper), calls = public_search(n, budget)
                    expected = p*min(min(a*q % p, p-a*q % p) for a in range(1, budget+1))
                    self.assertEqual((first, factor), (expected, p))
                    self.assertLessEqual((budget+1)*first, p*p)
                    self.assertTrue(lower < first <= upper < 2*first <= p*p)
                    self.assertTrue(all(k < p*p for k in calls))
                    self.assertLessEqual(len(calls), 2*(first-1).bit_length())

    def test_larger_prime_far_outside_the_balanced_interval(self):
        n = 803
        first, factor, bracket, calls = public_search(n, 2)
        self.assertEqual((first, factor, bracket), (33, 11, (32, 64)))
        self.assertEqual(calls, [1, 2, 4, 8, 16, 32, 64, 48, 40, 36, 34, 33])
        self.assertEqual(observations(n, 2, 64), [1, 11, 11, 1])
        self.assertEqual(observations(n, 2, n//3), [1]*4)
        self.assertEqual(len(calls)*4, 48)
        self.assertEqual(n//factor, 73)
        self.assertEqual(next(d for d in range(2, isqrt(n)+1) if n%d == 0), 11)


if __name__ == "__main__":
    unittest.main()
