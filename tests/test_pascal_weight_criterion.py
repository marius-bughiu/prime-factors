"""Exact and row-independent denominators for weighted signed Pascal prefixes."""
from itertools import accumulate, product
from math import comb, factorial, gcd, lcm
import unittest


def signed_values(n, size):
    return [(-1)**k * comb(n - 1, k) for k in range(size + 1)]


def discrepancies(values, weights):
    total = mass = 0
    yield 0
    for i, weight in enumerate(weights):
        total += weight * values[i]
        mass += weight
        yield total - mass * values[i + 1]


def required_by_weights(weights):
    result = 1
    for length, mass in enumerate(accumulate(weights), 1):
        result = lcm(result, length // gcd(length, mass))
    return result


class PascalWeightCriterionTests(unittest.TestCase):
    def test_linear_rows_recover_the_exact_denominator_for_all_short_words(self):
        # The result on the left comes from exact binomial discrepancies only.
        limit = 5
        row_numbers = set(range(1, 16)) | {k*factorial(k) for k in range(1, limit + 1)}
        rows = [(n, signed_values(n, limit)) for n in sorted(row_numbers)]
        tested = 0
        for weights in product((-1, 0, 1), repeat=limit):
            measured = 1
            for n, values in rows:
                for delta in discrepancies(values, weights):
                    measured = lcm(measured, n // gcd(n, delta))
            self.assertEqual(measured, required_by_weights(weights))
            for n, values in rows:
                transformed = [x**3 - 3*x*x + 7 for x in values]
                self.assertTrue(all(measured*d % n == 0 for d in discrepancies(transformed, weights)))
            tested += 1
        self.assertEqual(tested, 243)

    def test_alternating_signs_at_all_nine_window_lengths(self):
        weights = [(-1)**k for k in range(9)]
        self.assertEqual([required_by_weights(weights[:k]) for k in range(1, 10)],
                         [1, 1, 3, 3, 15, 15, 105, 105, 315])
        for length, candidate, expected_before, expected_after in (
                (5, 63, 0, 360), (7, 45, 0, 15120), (9, 105, 0, 2177280)):
            n = length * factorial(length)
            values = signed_values(n, length)
            prior, current = list(discrepancies(values, weights[:length]))[-2:]
            self.assertEqual((candidate*prior % n, candidate*current % n),
                             (expected_before, expected_after))
            self.assertEqual(315*current % n, 0)

    def test_final_mass_alone_does_not_control_the_prefix(self):
        values = signed_values(4, 3)
        weights = [1, 0, -1]
        self.assertEqual(sum(weights), 0)
        self.assertEqual(list(discrepancies(values, weights))[-1] % 4, 2)
        self.assertEqual(required_by_weights(weights), 2)

    def test_every_factor_in_a_binomial_denominator_is_necessary(self):
        for j in range(11):
            length = j + 1
            n = length * factorial(length)
            weights = [comb(k, j) for k in range(length)]
            delta = list(discrepancies(signed_values(n, length), weights))[-1]
            self.assertEqual(n // gcd(delta, n), j + 1)
            self.assertEqual(required_by_weights(weights), j + 1)

    def test_same_weights_at_two_first_prime_indices(self):
        period = (1, -1, 0)
        for n, p, mass, residue in ((2881, 43, 1, 67), (2747, 41, 0, 0)):
            self.assertEqual(n, p * 67)
            weights = [period[k % 3] for k in range(p)]
            self.assertEqual(sum(weights), mass)
            values = signed_values(n, p)
            deltas = [v % n for v in discrepancies(values, weights)]
            self.assertEqual(deltas[:-1], [0] * p)
            self.assertEqual(deltas[-1], residue)
            self.assertEqual(deltas[-1], (n // p) * mass % n)


if __name__ == "__main__":
    unittest.main()
