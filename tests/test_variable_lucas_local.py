"""Finite samples of local Lucas divisibility and exact population budgets."""

from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt
import unittest

from experiments.mixed_ratio_heights import jacobi


def recurrence(trace, norm, index, modulus=None):
    current, following = 0, 1
    for _ in range(index):
        current, following = following, trace * following - norm * current
        if modulus is not None:
            following %= modulus
    return current


class VariableLucasLocal(unittest.TestCase):
    def test_smaller_larger_both_and_neither(self):
        primes = [n for n in range(32, 64) if all(n % d for d in range(2, isqrt(n) + 1))]
        squares = {p: {k * k % p for k in range(1, p)} for p in primes}
        menu = [(P, Q) for P, Q in product(range(-3, 4), repeat=2)
                if P * Q and all(P * P != m * Q for m in (1, 2, 3, 4))]
        self.assertEqual(len(menu), 28)
        trials, products = Counter(), Counter()
        for p, q in combinations(primes, 2):
            N = p * q
            if N.bit_length() != 12:
                continue
            observations = set()
            positive_trace = set()
            for P, Q in menu:
                D = P * P - 4 * Q
                self.assertEqual(gcd(Q * D, N), 1)
                signs = [1 if D % v in squares[v] else -1 for v in (p, q)]
                E = N - jacobi(D, N)
                g = gcd(p - signs[0], q - signs[1])
                self.assertEqual(g % 2, 0)
                value = recurrence(P, Q, E, N)
                reduced = recurrence(P, Q, g)
                result = (value % p == 0, value % q == 0)
                self.assertEqual(result, (reduced % p == 0, reduced % q == 0))
                trials[result] += 1
                observations.add(result)
                if P > 0:
                    positive_trace.add(result)
                if (p, q, P, Q) in ((41, 61, -3, 1), (41, 61, -2, -3)):
                    self.assertEqual((E, g), (2500, 20))
                    self.assertEqual(value, 738 if P == -3 else 2440)
            self.assertEqual(observations, positive_trace)
            products["all"] += 1
            products["either"] += any(a or b for a, b in observations)
            products["exactly_one"] += any(a != b for a, b in observations)
            products["both"] += (True, True) in observations
        self.assertEqual(trials, {(False, False): 374, (True, False): 8,
                                  (False, True): 4, (True, True): 6})
        self.assertEqual(products, dict(all=14, either=4, exactly_one=2, both=2))

    def test_optimal_dyadic_cutoffs_for_the_proved_budget(self):
        X = 2**1023
        controls = [(2, 1, 518, 488)]
        controls += [(b, 2**b * (2 * 2**b + 1), t, k) for b, t, k in (
            (8, 508, 479), (64, 451, 421), (128, 386, 357), (256, 258, 228),
            (384, 130, 100), (448, 66, 36), (480, 34, 4), (482, 32, 2),
            (483, 31, 1), (484, 30, 0), (485, 29, -1), (511, 2, -1),
        )]
        for b, menu, chosen, exponent in controls:
            def small(T):
                return menu * (T // 2) * (2 * (b + 1) * (X + T) // 1023)

            def cost(T):
                return T * small(T) + 16 * X * X

            T = 1 << chosen
            best = cost(T)
            # Compare exact ratios cost(T)/T; after 2^1024 the increasing
            # small-index contribution alone exceeds the best bound.
            for t in range(1025):
                other = 1 << t
                self.assertLessEqual(best * other, cost(other) * T)
            self.assertGreater(small(1 << 1024) * T, best)
            self.assertEqual((T * X * X // (21000000 * best)).bit_length() - 1, exponent)
            if b == 484:
                self.assertLess(100 * 21000000 * best, 91 * T * X * X)
                self.assertGreater(100 * 21000000 * best, 90 * T * X * X)
