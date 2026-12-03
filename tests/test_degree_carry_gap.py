"""Finite-field polynomial controls for near-top Hasse derivatives."""

from math import comb
import unittest


def multiply(left, right, prime):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] = (coefficients[i + j] + a * b) % prime
    return coefficients


def derivative_degree(coefficients, order, prime):
    return max((i - order for i in range(order, len(coefficients))
                if coefficients[i] * comb(i, order) % prime), default=-1)


class DegreeCarryGapTests(unittest.TestCase):
    def test_degree_bound_over_near_top_orders(self):
        for prime in (2, 3, 5, 7, 11):
            for degree in range(2, 8):
                for polynomial in ([1] + [0] * (degree - 1) + [1],
                                   list(range(1, degree + 1)) + [1],
                                   [0] * degree + [1]):
                    power = [1]
                    for exponent in range(prime + 3):
                        end = degree * exponent
                        for order in range(max(0, end - prime + 1), end + 1):
                            observed = derivative_degree(power, order, prime)
                            if observed == -1:
                                continue
                            cap = min(end - order, prime - 1 - order % prime)
                            self.assertLessEqual(observed, cap)
                            self.assertLessEqual(cap - observed, degree - 2)
                            if cap == end - order:
                                self.assertEqual(observed, cap)
                        power = multiply(power, polynomial, prime)

    def test_sharp_binomials_and_zero_exception(self):
        for degree, exponent, prime in ((2, 3, 5), (3, 6, 17), (4, 5, 19), (5, 6, 29), (6, 7, 41)):
            polynomial = [1] + [0] * (degree - 1) + [1]
            power = [1]
            for _ in range(exponent):
                power = multiply(power, polynomial, prime)
            order = (degree - 1) * exponent
            cap = min(exponent, prime - 1 - order % prime)
            observed = derivative_degree(power, order, prime)
            self.assertEqual((observed, cap, cap - observed),
                             (exponent - degree, exponent - 2, degree - 2))
        # Even with C=3 and d=4, a pure monomial may have zero derivative.
        self.assertEqual(derivative_degree([0] * 20 + [1], 15, 19), -1)


if __name__ == '__main__':
    unittest.main()
