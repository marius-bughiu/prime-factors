"""Full-period and actual-window controls for inexpensive Jacobi sign tests."""
from hashlib import sha256
from itertools import combinations
from math import factorial, gcd, isqrt, lcm, prod
import unittest

from experiments.gap_coverage import primes_through
from experiments.mixed_ratio_heights import jacobi


def moduli(n, count, window=()):
    scale = lcm(factorial(count), *window)
    return [4*n*scale*i - 1 for i in range(1, count + 1)]


def eligible_odds(n, bits):
    largest = 2**bits - 1
    low = max(2**(bits - 1), (n + largest - 1)//largest)
    return range(low | 1, isqrt(n) + 1, 2)


def sampled_prime(bits, index, side):
    seed = f"pell-window-trivial-roots-v1/{bits}/{index}{side}"
    initial = int.from_bytes(sha256(seed.encode()).digest(), "big")
    primes = set(primes_through(2**bits - 1))
    count = 2**(bits - 2)
    for offset in range(count):
        candidate = 2**(bits - 1) + 2*((initial + offset) % count) + 1
        if candidate in primes:
            return candidate
    raise AssertionError("no prime in the prescribed bit range")


class DivisorSignPlateauTests(unittest.TestCase):
    def test_exact_complete_period(self):
        # A small CRT period allows exhaustive enumeration of all its units.
        n = 7
        for count in range(3):
            ds = moduli(n, count)
            period = prod(ds)
            units = [u for u in range(period) if gcd(u, period) == 1]
            survivors = [u for u in units if all(jacobi(u, d) == 1 for d in ds)]
            self.assertEqual(len(units), 2**count * len(survivors))

    def test_arbitrary_windows_include_nonunits_of_the_input(self):
        for n in (1, 3, 6, 15, 41, 143):
            for window in ((), (1,), (3, 9, 15, 21, 33, 99)):
                for count in (0, 1, 2, 8):
                    ds = moduli(n, count, window)
                    self.assertTrue(all(d % 4 == 3 and gcd(n, d) == 1 and (d + 1) % n == 0 for d in ds))
                    self.assertTrue(all(gcd(a, b) == 1 for a, b in combinations(ds, 2)))
                    for c in window:
                        self.assertTrue(all(gcd(c, d) == 1 and jacobi(c, d) == 1 for d in ds))
                    for c in range(1, n + 1, 2):
                        if n % c == 0:
                            self.assertTrue(all(jacobi(c, d) == 1 for d in ds))

    def test_generated_equal_width_interval(self):
        bits, index, count = 12, 2, 12
        p, q = sorted(sampled_prime(bits, index, side) for side in ("p", "q"))
        self.assertEqual((p, q, p*q), (2897, 3779, 10947763))
        window = eligible_odds(p*q, bits)
        primes = set(primes_through(window[-1]))
        self.assertEqual((window[0], window[-1], len(window), len(set(window) & primes)),
                         (2675, 3307, 317, 78))
        for forced, counts, largest_bits in (
                ((), [(163, 42), (34, 10), (11, 2), (8, 1)], 58),
                (window, [(317, 78)] * 4, 2120)):
            candidates = list(window)
            ds = moduli(p*q, count, forced)
            seen = []
            for i, d in enumerate(ds, 1):
                candidates = [c for c in candidates if jacobi(c, d) == 1]
                if i in (1, 4, 8, 12):
                    seen.append((len(candidates), len(set(candidates) & primes)))
            self.assertIn(p, candidates)
            self.assertEqual(seen, counts)
            self.assertEqual(ds[-1].bit_length(), largest_bits)


if __name__ == "__main__":
    unittest.main()
