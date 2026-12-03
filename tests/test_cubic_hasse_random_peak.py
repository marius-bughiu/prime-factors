"""Count actual outcomes of public product-index tables on every smooth curve at 91."""

from collections import Counter
from math import comb, gcd
import unittest

from test_cubic_hasse_content import cutoff
from test_cubic_hasse_degree_decoder import differences


def table_terms(n):
    h = (n-1)//2
    terms = []
    for cubes in range(h+1):
        for linear in range(h-cubes+1):
            power = 3*cubes+linear
            if power < 2*h:
                continue
            weight = comb(h, cubes)*comb(h-cubes, linear)*comb(power, 2*h) % n
            if weight:
                terms.append((linear, h-cubes-linear, power-2*h, weight))
    return terms


def observed(n, a, b, terms):
    last = cutoff(n)
    coefficients = [(j, w*pow(a, k, n)*pow(b, m, n) % n) for k, m, j, w in terms]
    values = [sum(c*pow(t, j, n) for j, c in coefficients) % n for t in range(last+1)]
    surviving = [v for v in differences(values, n) if v]
    return gcd(n, *values), gcd(n, surviving[-1]) if surviving else n


def local_count(p):
    terms = table_terms(p)
    smooth = silent = 0
    for a in range(p):
        for b in range(p):
            if (4*a**3+27*b*b) % p == 0:
                continue
            smooth += 1
            own = sum(c*pow(a, k, p)*pow(b, m, p) for k, m, j, c in terms if j == 0)
            silent += own % p == 0
    return smooth, silent


class RandomPeakTests(unittest.TestCase):
    def test_composite_entry_without_factoring_in_the_evaluator(self):
        n = 91
        terms = table_terms(n)
        self.assertEqual(len(terms), 8)
        outcomes = Counter(observed(n, a, b, terms) for a in range(n) for b in range(n)
                           if gcd(4*a**3+27*b*b, n) == 1)
        self.assertEqual(sum(outcomes.values()), 6552)
        self.assertEqual(sum(count for (content, _), count in outcomes.items()
                             if content in (7, 13)), 1296)
        self.assertEqual(sum(count for (_, peak), count in outcomes.items()
                             if peak in (7, 13)), 6480)
        self.assertEqual(outcomes[91, 91], 72)
        self.assertEqual(24*n+1, 2185)

    def test_last_difference_on_a_legendre_curve_with_two_ordinary_primes(self):
        n = 5429
        h = (n-1)//2
        # F = X^3-X, translated from the Legendre parameter 2.
        terms = []
        for j in range(h % 2, h+1, 2):
            k = (h+j)//2
            weight = (-1)**(h-k)*comb(h, k)*comb(2*h+j, j) % n
            if weight:
                terms.append((j, weight))
        row = [sum(w*pow(t, j, n) for j, w in terms) % n for t in range(cutoff(n)+1)]
        peak = max((i, v) for i, v in enumerate(differences(row, n)) if v)
        self.assertEqual((len(row), gcd(n, *row)), (43, 1))
        self.assertEqual((peak, gcd(n, peak[1])), ((32, 2848), 89))

    def test_independent_local_counts_on_the_benchmark_pair(self):
        self.assertEqual(local_count(31), (930, 90))
        self.assertEqual(local_count(59), (3422, 348))


if __name__ == "__main__":
    unittest.main()
