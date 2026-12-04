"""Public prefix decisions using integer binomials, independently of the thresholds."""
from math import comb, gcd, isqrt
import unittest


def observations(n, b, k):
    return [gcd(comb(row, k), n) for a in range(1, b + 1)
            for row in (a * n - 1, a * n + k)]


class TwoSidedMenuTests(unittest.TestCase):
    def test_complete_public_ranges(self):
        primes = [n for n in range(2, 35)
                  if all(n % d for d in range(2, isqrt(n) + 1))]
        for p in primes:
            for q in primes:
                if not p < q < 2 * p or p * q > 260:
                    continue
                n = p * q
                for b in range(1, min(p, 5)):
                    cap = n // (b + 1)
                    actual = [any(x > 1 for x in observations(n, b, k))
                              for k in range(cap + 1)]
                    t = actual.index(True)
                    self.assertEqual(actual, [False] * t + [True] * (cap + 1 - t))
                    distance = min(min(a*q % p, p - a*q % p) for a in range(1, b + 1))
                    self.assertEqual(t, p * distance)
                    self.assertLessEqual((b + 1) * distance, p)
                    self.assertEqual(set(observations(n, b, t)) - {1}, {p})
                    self.assertEqual(gcd(t, n), p)

    def test_binary_search_on_a_chosen_input(self):
        n, b = 3763, 4
        low, high = 0, n // (b + 1)
        self.assertEqual(high, 752)
        probes = []
        while high - low > 1:
            mid = (low + high) // 2
            probes.append(mid)
            if any(x > 1 for x in observations(n, b, mid)):
                high = mid
            else:
                low = mid
        self.assertEqual(high, 53)
        self.assertEqual(gcd(high, n), 53)
        self.assertEqual(observations(n, b, high), [1, 1, 1, 1, 53, 1, 1, 1])
        self.assertEqual(len(probes), 9)
        self.assertEqual(gcd(comb(n - 1, 53 * 18), n), 53)
        self.assertEqual(62**2 - n, 9**2)
        self.assertEqual(425**2 - 48*n, 1)


if __name__ == '__main__':
    unittest.main()
