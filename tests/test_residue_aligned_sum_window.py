"""Public sum progressions and ordinary baselines under a supplied common remainder."""
from itertools import combinations
from math import gcd, isqrt
import unittest


def sums_from_product(n, m):
    lower = isqrt(4*n - 1) + 1
    upper = isqrt((9*n - 1) // 2)
    first = lower + (n + 1 - lower) % (m*m)
    return lower, upper, range(first, upper + 1, m*m)


def split_from_sum(n, s):
    discriminant = s*s - 4*n
    gap = isqrt(discriminant)
    if gap*gap != discriminant or (s-gap) % 2:
        return None
    return (s-gap)//2, (s+gap)//2


class ResidueAlignedSumWindowTests(unittest.TestCase):
    def test_examples_and_comparison_costs(self):
        for p, q, m, expected in [
            (67, 73, 3, (140, 148, 140, 36, 3, 3, 1, 33)),
            (9601, 13633, 64, (22882, 24269, 23234, 16257024, 52, 24, 177, 253)),
            (9601, 19073, 64, (27065, 28706, 28674, 89718784, 62, 1, 805, 300)),
        ]:
            n = p*q
            low, high, sums = sums_from_product(n, m)
            s, = sums
            trial = [
                d for d in range(isqrt(n//2) + 1, isqrt(n) + 1)
                if d % 2 and d % m == 1
            ]
            first_trial = next(i for i, d in enumerate(trial, 1) if n % d == 0)
            first_midpoint = isqrt(n) + 1
            visits = (p+q)//2 - first_midpoint + 1
            self.assertEqual((low, high, s, s*s-4*n, len(trial), first_trial,
                              visits, isqrt(2*n)//m + 1), expected)
            self.assertEqual(split_from_sum(n, s), (p, q))
        self.assertEqual(9601*13633, 130890433)
        self.assertEqual(9601*19073, 183119873)
        self.assertEqual(gcd(9601-1, 19073-1), 128)

    def test_all_promised_small_pairs(self):
        primes = [x for x in range(3, 250, 2) if all(x % d for d in range(2, isqrt(x)+1))]
        for p, q in combinations(primes, 2):
            if q >= 2*p:
                continue
            n = p*q
            for m in range(2, 13):
                if p % m != 1 or q % m != 1:
                    continue
                lo, hi, sums = sums_from_product(n, m)
                brute = [s for s in range(lo, hi+1) if (s-n-1) % (m*m) == 0]
                self.assertEqual(list(sums), brute)
                self.assertLessEqual(len(sums), (hi-lo)//(m*m)+1)
                self.assertIn(p+q, sums)
                self.assertEqual([s for s in sums if split_from_sum(n, s)], [p+q])
        self.assertEqual(list(sums_from_product(127*241, 3)[2]), [350, 359, 368])
        self.assertEqual(list(sums_from_product(127*241, 6)[2]), [368])

    def test_product_remainder_alone(self):
        for p, q, expected in [(23, 29, []), (23, 41, [62])]:
            n = p*q
            self.assertEqual(n % 3, 1)
            self.assertEqual((p%3, q%3), (2, 2))
            _, _, sums = sums_from_product(n, 3)
            self.assertEqual(list(sums), expected)
            self.assertNotIn(p+q, sums)
            self.assertTrue(all(split_from_sum(n, s) is None for s in sums))


if __name__ == '__main__':
    unittest.main()
