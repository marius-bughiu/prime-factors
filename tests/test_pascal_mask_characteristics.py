"""Check the exact cyclic orders by polynomial division over small prime fields."""
from math import comb, gcd, prod
import unittest


def digits(value, radix):
    result = []
    while value:
        value, digit = divmod(value, radix)
        result.append(digit)
    return result


def trimmed(coefficients):
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def order_over(mask, prime):
    """Degree remaining after cancelling the cyclic period polynomial."""
    n = len(mask)
    left, right = [prime - 1] + [0] * (n - 1) + [1], trimmed(mask[:])
    while right:
        inverse = pow(right[-1], -1, prime)
        while len(left) >= len(right):
            shift = len(left) - len(right)
            scale = left[-1] * inverse % prime
            for j, value in enumerate(right):
                left[shift + j] = (left[shift + j] - scale * value) % prime
            trimmed(left)
        left, right = right, left
    return n + 1 - len(left)


def actual_mask(p, q):
    n = p * q
    return [int(gcd(comb(n - 1, k), n) == 1) for k in range(n)]


class PascalMaskCharacteristicTests(unittest.TestCase):
    def test_orders_from_integer_binomials_including_period_characteristics(self):
        for p, q in [(2, 7), (3, 5), (3, 19), (5, 23), (7, 11),
                     (7, 113), (11, 19), (17, 61), (13, 157)]:
            mask = actual_mask(p, q)
            mass = prod(d + 1 for d in digits(q - 1, p))
            self.assertEqual(p * mass, sum(mask))
            for characteristic in {2, 3, 5, 7, 11, 13, p, q}:
                degree = order_over(mask, characteristic)
                self.assertEqual(degree, p*q - p + int(mass % characteristic != 0))
                if p != 2:
                    self.assertEqual([x for x in (p*q-degree, p*q+1-degree) if x % 2], [p])

    def test_balanced_binary_order(self):
        primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
        for p in primes:
            for q in primes:
                if p < q < 2 * p:
                    mask = actual_mask(p, q)
                    self.assertEqual(sum(mask), 2*p*(q-p))
                    self.assertEqual(order_over(mask, 2), p*q-p)

    def test_cyclotomic_units_are_specific_to_the_lucas_word(self):
        # A non-Pascal seven-block word has an extra cubic factor in characteristic two.
        mask = [int(k // 3 in (0, 1, 3)) for k in range(21)]
        self.assertEqual(order_over(mask, 2), 10)
        self.assertEqual(order_over(mask, 5), 19)

    def test_selected_product_at_characteristic_equal_to_the_smaller_prime(self):
        p, q = 13, 157
        mask = actual_mask(p, q)
        self.assertEqual(digits(q - 1, p), [0, 12])
        self.assertEqual(sum(mask), 169)
        self.assertEqual(order_over(mask, p), 2028)
        self.assertEqual(order_over(mask, 2), 2029)
        self.assertEqual(order_over(mask, q), 2029)
        self.assertEqual(gcd(comb(p*q-1, 13), p*q), p)


if __name__ == "__main__":
    unittest.main()
