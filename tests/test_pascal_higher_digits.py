"""Check canonical Pascal digits against elementary symmetric interval labels."""

from itertools import combinations
from math import comb, factorial, gcd
import unittest


def signed(n, k):
    return (-1) ** k * comb(n - 1, k)


def digit(value, n, position):
    return value // n**position % n


def scaled_coefficients(u, v):
    """Expand v! times both prefixes by choosing omitted denominators."""
    common = factorial(v)
    coefficients = []
    for order in range(v + 1):
        total = 0
        for indices in combinations(range(1, v + 1), order):
            if all(j <= u for j in indices):
                continue
            term = common
            for j in indices:
                term //= j
            total += term
        coefficients.append((-1)**order * total)
    return coefficients


class PascalHigherDigitsTests(unittest.TestCase):
    def test_corrected_polynomial_and_canonical_carry(self):
        for n in (15, 21, 35, 55, 77, 91, 143, 221, 1009):
            for v in range(1, 8):
                for u in range(v):
                    with self.subTest(n=n, u=u, v=v):
                        d = factorial(v)
                        a = signed(n, v) - signed(n, u)
                        coefficients = scaled_coefficients(u, v)
                        self.assertEqual(d*a, sum(f*n**i for i, f in enumerate(coefficients)))
                        carry = 0
                        partial = 0
                        for i in range(v+4):
                            f = coefficients[i] if i <= v else 0
                            corrected, remainder = divmod(d*a-partial, n**i)
                            self.assertEqual(remainder, 0)
                            self.assertEqual(corrected % n, f % n)
                            carry, remainder = divmod(d*digit(a, n, i) + carry - f, n)
                            self.assertEqual(remainder, 0)
                            if all(abs(label) < n for label in coefficients):
                                self.assertLessEqual(0, carry)
                                self.assertLessEqual(carry, d)
                            partial += f*n**i

    def test_third_digit_selects_a_product_dependent_label(self):
        # Both inputs have factor 41. Only one selected label contains it.
        for n, lower, carry, third, divisor in (
            (2911, 339, 84, 82, 41),
            (2747, 503, 132, 932, 1),
        ):
            with self.subTest(n=n):
                left, right = signed(n, 3), signed(n, 6)
                d = factorial(6)
                _, minus_b1, b2, *_ = scaled_coefficients(3, 6)
                self.assertEqual((-minus_b1, b2), (444, 904))
                self.assertEqual(gcd(n, minus_b1*b2*d), 1)
                self.assertEqual((left % n, right % n), (1, 1))
                self.assertEqual((gcd(digit(left, n, 2), n), gcd(digit(right, n, 2), n)), (1, 1))
                # Modulo N³ suffices: raising the input precision changes neither digit.
                delta = (right % n**3 - left % n**3) % n**3
                self.assertEqual((digit(delta, n, 1), digit(delta, n, 2)), (lower, third))
                self.assertEqual(d * lower - minus_b1, n * carry)
                self.assertEqual(carry % d, -minus_b1 * pow(n, -1, d) % d)
                self.assertEqual((d*third-b2+carry) % n, 0)
                self.assertEqual((gcd(n, third), gcd(n, b2-carry)), (divisor, divisor))

    def test_size_bound_and_unit_or_zero(self):
        self.assertEqual((factorial(170) + factorial(169)).bit_length(), 1020)
        self.assertEqual((factorial(171) + factorial(170)).bit_length(), 1027)
        for p, q in ((11, 13), (31, 37), (151, 157), (887, 907)):
            n = p * q
            for v in range(1, 7):
                if factorial(v + 1) + factorial(v) >= p:
                    continue
                for u in range(v):
                    delta = signed(n, v) - signed(n, u)
                    values = [digit(delta, n, i) for i in range(v + 4)]
                    self.assertTrue(all(x == 0 or gcd(x, n) == 1 for x in values))


if __name__ == '__main__':
    unittest.main()
