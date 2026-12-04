"""Direct Dedekind-score differences compared with the hidden-prime lag formula."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
import unittest


@lru_cache(maxsize=None)
def score_numerator(a, n):
    """Integer n * 12 s(a,n) via Euclidean reciprocity; gcd(a,n) must be 1."""
    if n == 1:
        return 0
    smaller = score_numerator(n % a, a)
    result, remainder = divmod(n*n + a*a + 1 - 3*a*n - n*smaller, a)
    if remainder:
        raise ArithmeticError("nonintegral Dedekind numerator")
    return result


def direct_lags(n):
    groups = defaultdict(list)
    for a in range(1, n):
        if gcd(a, n) == 1:
            groups[score_numerator(a, n) % n].append(a)
    fractional, equal = Counter(), Counter()
    for group in groups.values():
        for a in group:
            for b in group:
                if a == b or a*b % n == 1:
                    continue
                gap = (b-a) % n
                fractional[gap] += 1
                if score_numerator(a, n) == score_numerator(b, n):
                    equal[gap] += 1
    return fractional, equal


def legendre(a, p):
    value = pow(a % p, (p-1)//2, p)
    return -1 if value == p-1 else value


class DedekindLagCountTests(unittest.TestCase):
    def test_exact_congruence_histogram_including_zero_discriminants(self):
        for p, q in ((3, 5), (5, 7), (7, 13), (11, 13), (13, 19), (13, 31), (73, 131)):
            n = p*q
            measured, _ = direct_lags(n)
            for h in range(1, n):
                predicted = 0
                for divisor, other in ((p, q), (q, p)):
                    if h % divisor == 0:
                        predicted += (divisor - 3)*(1 + legendre(h*h + 4, other))
                self.assertEqual(measured[h], predicted, (n, h))
            self.assertEqual(sum(measured.values()), 2*(p-3)*(q-3))

    def test_sawtooth_checks_independent_of_reciprocity(self):
        for n in (35, 91, 143):
            for a in range(1, n):
                if gcd(a, n) == 1:
                    direct = sum(3*(2*k-n)*(2*(a*k % n)-n) for k in range(1, n))
                    self.assertEqual(score_numerator(a, n)*n, direct)

    def test_shortest_gap_can_select_either_factor_or_exceed_both(self):
        for n, first, fractional, whole in ((35, 5, 4, 0), (247, 19, 32, 8),
                                             (143, 26, 20, 4), (9563, 438, 140, 48)):
            observed, exact = direct_lags(n)
            self.assertEqual((min(observed), observed[first], exact[first]),
                             (first, fractional, whole))
        n = 9563
        self.assertEqual(score_numerator(39, n) % n, score_numerator(477, n) % n)
        self.assertEqual(gcd(477-39, n), 73)
        self.assertEqual(n//73, 131)
        self.assertEqual(legendre(438**2 + 4, 131), 1)


if __name__ == "__main__":
    unittest.main()
