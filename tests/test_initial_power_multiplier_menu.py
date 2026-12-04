"""Enumerate initial menus and their first separating exponents."""

from collections import Counter
from itertools import product
from math import gcd
import unittest


def first_separation(r, s, x, y, budget):
    """The coordinates x,y are additive residues in cyclic groups."""
    return next((m for m in range(1, budget + 1)
                 if (m*x % r == 0) != (m*y % s == 0)), None)


def totient_tail(size, bound):
    return sum(sum(gcd(j, d) == 1 for j in range(1, d + 1))
               for d in range(bound + 1, size + 1) if size % d == 0)


class InitialPowerMultiplierMenuTests(unittest.TestCase):
    def test_small_groups_and_first_exponent(self):
        for r, s in product(range(1, 13), repeat=2):
            horizon = max(r, s)
            firsts = Counter()
            for x, y in product(range(r), range(s)):
                d, e = r//gcd(x, r), s//gcd(y, s)
                observed = first_separation(r, s, x, y, horizon)
                self.assertEqual(observed, min(d, e) if d != e else None)
                firsts[observed] += 1
            if gcd(r, s) != 1:
                continue
            remaining = r*s
            for b in range(1, horizon + 1):
                remaining -= firsts[b]
                with self.subTest(r=r, s=s, budget=b):
                    self.assertEqual(remaining, totient_tail(r, b)*totient_tail(s, b) + 1)

    def test_cutoff_and_coprimality_boundaries(self):
        self.assertTrue(all(first_separation(2, 3, x, y, 0) is None
                            for x, y in product(range(2), range(3))))
        failures = [(x, y) for x, y in product(range(2), repeat=2)
                    if first_separation(2, 2, x, y, 2) is None]
        self.assertEqual(failures, [(0, 0), (1, 1)])

    def test_prime_above_initial_menu(self):
        for large in (5, 7, 11, 13):
            for a in range(1, large):
                size = a*large
                for b in range(a, large):
                    count = sum(size//gcd(x, size) > b for x in range(size))
                    self.assertEqual(count, size - a)
                    self.assertEqual(totient_tail(size, b), size - a)

    def test_powered_bases_on_one_product(self):
        p, q = 13, 71
        n = p*q
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        # The same unit is kept for every multiplier in this trajectory.
        firsts = Counter()
        for u in units:
            first = next((m for m in range(1, 7)
                          if 1 < gcd(pow(u, (n - 1)*m, n) - 1, n) < n), None)
            firsts[first] += 1
        self.assertEqual(firsts, {1: 156, 2: 136, 3: 272, 5: 32, 6: 240, None: 4})
        gp, gq = gcd(p - 1, n - 1), gcd(q - 1, n - 1)
        r, s = (p - 1)//gp, (q - 1)//gq
        self.assertEqual((r, s, gp*gq), (6, 35, 4))
        for b in range(1, 7):
            missed = len(units) - sum(firsts[m] for m in range(1, b + 1))
            self.assertEqual(missed, gp*gq*(totient_tail(r, b)*totient_tail(s, b) + 1))


if __name__ == "__main__":
    unittest.main()
