"""Direct integer controls for binomially weighted signed Pascal prefixes."""
from math import comb, factorial, gcd
import unittest


def signed(n, k):
    return (-1) ** k * comb(n - 1, k)


def moment(values, j, length):
    weighted = sum(comb(k, j) * values[k] for k in range(length))
    endpoint = comb(length, j + 1) * values[length]
    return weighted, endpoint


class PascalPrefixMomentTests(unittest.TestCase):
    def test_literal_polynomials_for_all_small_moduli(self):
        observations = 0
        for n in range(1, 43):
            entries = [signed(n, k) for k in range(n + 5)]
            for values in (entries, [2 - 3*x + x*x for x in entries],
                           [x**3 - 7 for x in entries]):
                for j in sorted({*range(9), n - 1, n + 1}):
                    for length in range(n + 5):
                        weighted, endpoint = moment(values, j, length)
                        discrepancy = weighted - endpoint
                        self.assertEqual(((j + 1) * discrepancy) % n, 0)
                        divisor = gcd(j + 1, n)
                        self.assertEqual(discrepancy % (n // divisor), 0)
                        if divisor == 1:
                            self.assertEqual(weighted % n, endpoint % n)
                        observations += 1
        self.assertEqual(observations, 36270)

    def test_boolean_and_polynomial_observations_on_the_same_prefix(self):
        n = 943
        length = (2 * n) // 3
        entries = [signed(n, k) % n for k in range(length + 1)]
        unit_count = sum(gcd(x, n) == 1 for x in entries[:-1])
        self.assertEqual((unit_count, length - unit_count), (513, 115))
        self.assertEqual((gcd(unit_count, n), gcd(length - unit_count, n)), (1, 23))

        # Either exponent yields the same residues. The factorial uses N alone.
        exponent = factorial(n - 1)
        for x in set(entries):
            self.assertEqual(pow(x, exponent, n), pow(x, 440, n))
        values = [pow(x, 440, n) for x in entries]
        self.assertEqual(set(values[:-1]), {1, 575})
        self.assertEqual(values.count(575), 115)
        self.assertEqual(values[length], 1)
        for j, observed in ((0, (628, 628)), (1, (734, 734)), (22, (574, 533))):
            weighted, endpoint = moment(values, j, length)
            self.assertEqual((weighted % n, endpoint % n), observed)
        self.assertEqual(gcd(574 - 533, n), 41)
        self.assertEqual(gcd(23, n), 23)

    def test_repeated_factors_require_the_full_annihilator(self):
        n, j, length = 27, 8, 9
        entries = [signed(n, k) for k in range(length + 1)]
        weighted, endpoint = moment(entries, j, length)
        delta = (weighted - endpoint) % n
        self.assertEqual((weighted % n, endpoint % n, delta), (1, 25, 3))
        self.assertEqual([t for t in range(1, 10) if t*delta % n == 0], [9])

    def test_first_degree_at_which_an_ordinary_index_power_can_fail(self):
        for p, q in ((3, 5), (5, 5), (5, 7), (7, 13), (11, 19), (23, 41)):
            n = p * q
            end = signed(n, p)
            for degree in range(p):
                discrepancy = sum(k**degree * (signed(n, k) - end) for k in range(p))
                self.assertEqual(discrepancy % n, (-q if degree == p-1 else 0) % n)


if __name__ == "__main__":
    unittest.main()
