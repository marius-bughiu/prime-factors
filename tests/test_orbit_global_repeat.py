"""Independently check the comparison budget after the first full orbit repeat."""

from itertools import combinations, product
from math import gcd
import unittest

from test_orbit_comparison_schedule import all_pairs, history


def prime_factors(n):
    return [p for p in range(2, n+1)
            if n % p == 0 and all(p % k for k in range(2, p))]


def comparisons(m, period):
    pairs = [(m, m+period//r) for r in prime_factors(period)]
    if m:
        pairs.insert(0, (m-1, m-1+period))
    return pairs


def differences(m, period, pairs):
    divisors = [d for d in range(1, period+1) if period % d == 0]
    masks = {}
    for tail, d in product(range(m+1), divisors):
        orbit = history(tail, d, m+period)
        masks[tail, d] = sum(1 << k for k, (i, j) in enumerate(pairs) if orbit[i] == orbit[j])
    return {masks[mu, a] ^ masks[nu, b] for (mu, a), (nu, b) in combinations(masks, 2)
            if max(mu, nu) == m and a*b//gcd(a, b) == period}


class GlobalRepeatTests(unittest.TestCase):
    def test_sufficiency_including_prime_powers_and_zero_tail(self):
        for m in range(5):
            for period in range(1, 38):
                pairs = comparisons(m, period)
                self.assertEqual(len(pairs), len(prime_factors(period)) + int(m > 0))
                self.assertTrue(all(0 <= i < j <= m+period for i, j in pairs))
                self.assertNotIn(0, differences(m, period, pairs), (m, period))
        self.assertEqual(comparisons(0, 1), [])

    def test_no_smaller_observable_schedule(self):
        for m in range(3):
            for period in (1, 2, 3, 4, 6, 8, 10):
                optimum = len(comparisons(m, period))
                if not optimum:
                    continue
                pairs = all_pairs(m + period)
                distinguishing = differences(m, period, pairs)
                for cells in combinations(range(len(pairs)), optimum-1):
                    mask = sum(1 << k for k in cells)
                    self.assertTrue(any(mask & d == 0 for d in distinguishing), (m, period, cells))

    def test_first_global_repeat_and_direct_residue_differences(self):
        n = 2537
        seen, trace = {}, []
        x = 6
        while x not in seen:
            seen[x] = len(trace)
            trace.append(x)
            x = (x*x-2) % n
        tail = seen[x]
        period = len(trace)-tail
        trace.append(x)
        self.assertEqual((tail, period, len(trace)-1, x), (2, 10, 12, 1154))
        pairs = comparisons(tail, period)
        self.assertEqual(pairs, [(1, 11), (2, 7), (2, 4)])
        self.assertEqual([gcd(trace[j]-trace[i], n) for i, j in pairs], [1, 43, 59])


if __name__ == "__main__":
    unittest.main()
