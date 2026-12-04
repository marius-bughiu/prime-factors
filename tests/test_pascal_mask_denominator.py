"""Exact cyclic recurrence orders from integer polynomials and direct Pascal entries."""
import math
import unittest


def primitive(coefficients):
    """Primitive integer representative of a rational polynomial up to scaling."""
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    if not coefficients:
        return []
    content = math.gcd(*coefficients)
    if coefficients[-1] < 0:
        content = -content
    return [value // content for value in coefficients]


def polynomial_gcd(left, right):
    left, right = primitive(left[:]), primitive(right[:])
    while right:
        remainder = left
        while len(remainder) >= len(right):
            shift = len(remainder) - len(right)
            dividend_lead, divisor_lead = remainder[-1], right[-1]
            remainder = [value * divisor_lead for value in remainder]
            for i, value in enumerate(right):
                remainder[shift + i] -= value * dividend_lead
            remainder = primitive(remainder)
        left, right = right, remainder
    return left


def period_polynomial(length):
    return [-1] + [0] * (length - 1) + [1]


def pascal_mask(n):
    return [int(math.gcd(math.comb(n - 1, k), n) == 1) for k in range(n)]


class PascalMaskDenominatorTests(unittest.TestCase):
    def test_exact_common_factor_from_integer_binomials(self):
        for p, q in [(2, 3), (3, 5), (5, 7), (3, 23), (7, 11),
                     (11, 19), (7, 53), (7, 113)]:
            n = p * q
            mask = pascal_mask(n)
            common = polynomial_gcd(mask, period_polynomial(n))
            self.assertEqual(common, [1] * p)
            degree = n + 1 - len(common)
            self.assertEqual(n + 1 - degree, p)
            differences = [(mask[i] - mask[i - 1]) for i in range(n)]
            # The q delayed first differences sum to zero at every cyclic index.
            for k in range(n):
                self.assertEqual(sum(differences[(k - p*j) % n] for j in range(q)), 0)

    def test_every_nonconstant_binary_word_at_small_prime_lengths(self):
        for q in (2, 3, 5, 7):
            for raw in range(1, (1 << q) - 1):
                for width in (2, 3):
                    mask = [(raw >> (k // width)) & 1 for k in range(width*q)]
                    self.assertEqual(polynomial_gcd(mask, period_polynomial(width*q)),
                                     [1] * width)

    def test_degenerate_words_and_composite_length(self):
        self.assertEqual(polynomial_gcd([1] * 15, period_polynomial(15)), [1] * 15)
        self.assertEqual(polynomial_gcd([0] * 15, period_polynomial(15)), period_polynomial(15))
        mask = [1, 1, 1, 0, 0, 0] * 2
        # The four-block word alternates and already has period six.
        self.assertGreater(len(polynomial_gcd(mask, period_polynomial(12))), 3)

    def test_selected_nonbalanced_product(self):
        p, q = 7, 113
        n = p * q
        mask = pascal_mask(n)
        selected = [k for k in range(q) if mask[p * k]]
        self.assertEqual(selected, [0, 7, 14, 49, 56, 63, 98, 105, 112])
        self.assertEqual(sum(mask), 63)
        self.assertEqual(n - p + 1, 785)
        self.assertEqual(math.gcd(math.comb(n - 1, 7), n), 7)


if __name__ == "__main__":
    unittest.main()
