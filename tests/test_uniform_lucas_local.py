"""Compare unit-norm counts to direct Lucas terms at the public index."""

from collections import Counter
from itertools import product
from math import gcd
import unittest


def observed(p, q, trace):
    n = p * q
    squares = [{i * i % k for i in range(1, k)} for k in (p, q)]
    signs = Counter()
    singular = 0
    for norm in range(n):
        if gcd(norm, n) != 1:
            continue
        disc = trace * trace - 4 * norm
        if gcd(disc, n) != 1:
            singular += 1
            continue
        ep, eq = (1 if disc % k in sq else -1 for k, sq in zip((p, q), squares))
        a, b = 0, 1
        for _ in range(n - ep * eq):
            a, b = b, (trace * b - norm * a) % n
        signs[ep, eq, a % p == 0, a % q == 0] += 1
    return signs, singular


class UniformLucasLocal(unittest.TestCase):
    def test_exact_counts_per_sign_and_trace(self):
        # Entries list unit draws with singular D, p only, q only, both, neither.
        cases = {(5, 7): (9, 2, 0, 5, 8), (7, 13): (17, 10, 2, 5, 38),
                 (11, 19): (27, 40, 10, 21, 82), (13, 17): (27, 18, 10, 5, 132),
                 (17, 19): (33, 8, 6, 65, 176), (19, 23): (39, 28, 20, 5, 304),
                 (23, 31): (51, 60, 42, 13, 494)}
        for (p, q), counts in cases.items():
            n = p * q
            actual, singular = observed(p, q, 1)
            # A different signed unit trace is fixed from the public product.
            trace = -(n % 11 + 1)
            if gcd(trace, n) > 1:
                trace = -2
            self.assertEqual(observed(p, q, trace), (actual, singular))
            total = Counter()
            for ep, eq in product((-1, 1), repeat=2):
                ap, aq = (p - ep - 1) // 2, (q - eq - 1) // 2
                z = (gcd(p - ep, q - eq) - 1) // 2
                for a, b in product((False, True), repeat=2):
                    predicted = (z if a else ap - z) * (z if b else aq - z)
                    self.assertEqual(actual[ep, eq, a, b], predicted)
                    total[a, b] += predicted
            self.assertEqual((singular, total[True, False], total[False, True],
                              total[True, True], total[False, False]), counts)
            self.assertEqual(sum(counts), (p - 1) * (q - 1))
            self.assertEqual(sum(counts[1:]), (p - 2) * (q - 2))


if __name__ == "__main__":
    unittest.main()
