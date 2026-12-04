"""Test the order of the actual binomial gcds without using Lucas thresholds."""
from collections import Counter
from math import comb, gcd
import unittest

from experiments.gap_coverage import primes_through


def pair(n, a, k):
    return gcd(comb(a*n-1, k), n), gcd(comb(a*n+k, k), n)


class PascalMenuProperGcdTests(unittest.TestCase):
    def test_all_prefixes_of_every_menu_below_the_prime_square(self):
        counts = Counter()
        patterns = set()
        for p in primes_through(13):
            for q in primes_through(31):
                if q <= p:
                    continue
                n = p*q
                counts['pairs'] += 1
                for k in range(p*p):
                    first = None
                    for a in range(1, p):
                        falling, rising = pair(n, a, k)
                        if first is None and max(falling, rising) > 1:
                            first = falling if falling > 1 else rising
                            if a > 1:
                                self.assertTrue(falling in (1, p) and rising in (1, p))
                            labels = {1: '1', p: 'p', q: 'q', n: 'N'}
                            patterns.add((labels[falling], labels[rising]))
                        # The prefix ending at a is the full public menu for B=a.
                        counts['menus'] += 1
                        if first is not None:
                            self.assertEqual(first, p, (n, k, a))
                            counts['positive'] += 1
        self.assertEqual(counts, {'pairs': 45, 'menus': 20460, 'positive': 17757})
        self.assertEqual(patterns, {('1', 'p'), ('p', '1'), ('p', 'p'), ('p', 'q'), ('p', 'N')})

    def test_doubling_and_scan_order(self):
        n = 35
        probes = [1, 2, 4, 8, 16]
        self.assertEqual([pair(n, 1, k) for k in probes], [(1, 1)]*4 + [(5, 35)])
        self.assertGreater(2*probes[-1], 5**2)
        self.assertEqual(gcd(probes[-1], n), 1)
        self.assertEqual([pair(n, a, 8) for a in (1, 2, 3)], [(1, 1), (1, 5), (35, 1)])
        self.assertEqual(pair(143, 1, 32), (11, 13))
        # A final rising entry can lose the split even at the first positive power of two.
        n = 3337
        self.assertEqual([pair(n, 1, 2**j) for j in range(11)], [(1, 1)]*11)
        self.assertEqual(pair(n, 1, 2048), (47, n))

    def test_failure_at_the_square_for_odd_factors(self):
        self.assertEqual([pair(15, a, 9) for a in (1, 2)], [(1, 1), (15, 1)])


if __name__ == '__main__':
    unittest.main()
