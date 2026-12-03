"""Exact rational controls for the degree-13 and degree-11 certificates."""

import unittest
from fractions import Fraction
from math import comb, factorial, prod


def linear_solution(rows):
    augmented = [list(map(Fraction, row)) for row in rows]
    for i in range(len(rows)):
        pivot = next(j for j in range(i, len(rows)) if augmented[j][i])
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        value = augmented[i][i]
        augmented[i] = [x / value for x in augmented[i]]
        for j, row in enumerate(augmented):
            if i != j:
                multiplier = row[i]
                augmented[j] = [x - multiplier * y for x, y in zip(row, augmented[i])]
    return [row[-1] for row in augmented]


def sine_moment(i):
    # Integral of sin(theta)^(2*i+1) over 0..pi/2.
    return Fraction(4**i * factorial(i)**2, factorial(2*i+1))


def divide_at_root(coefficients, root):
    quotient = [coefficients[-1]]
    for c in reversed(coefficients[1:-1]):
        quotient.append(c + root * quotient[-1])
    return list(reversed(quotient)), coefficients[0] + root * quotient[-1]


class OddGridDegreeThirteenTests(unittest.TestCase):
    def test_tangent_polynomial(self):
        nodes = [Fraction(1, 3), Fraction(2, 3), Fraction(9, 10)]
        values = [[s**(2*i+1) for i in range(7)] + [1] for s in nodes + [1]]
        derivatives = [[(2*i+1) * s**(2*i) for i in range(7)] + [0] for s in nodes]
        coeff = linear_solution(values + derivatives)

        residual = [Fraction(1)] + [Fraction(0)] * 13
        for i, c in enumerate(coeff):
            residual[2*i+1] = -c
        for node in [1] + nodes + nodes:
            residual, remainder = divide_at_root(residual, node)
            self.assertEqual(remainder, 0)
        self.assertTrue(all(c < 0 for c in residual))  # Removed x-1 instead of 1-x.
        for i in range(13):
            bernstein = sum(coeff[j] * comb(12-2*j, i-2*j) for j in range(i//2+1))
            self.assertGreater(bernstein, 0)

        modes = [sum(coeff[i] * (-1)**j * comb(2*i+1, i-j) / 4**i for i in range(j, 7))
                 for j in range(7)]
        self.assertTrue(all(c > 0 for c in modes))
        finite_mean_lower = sum(c * (Fraction(7, 11*m) - Fraction(11*m, 14*51**2))
                                for c, m in zip(modes, range(1, 14, 2)))
        self.assertGreater(finite_mean_lower, Fraction(923, 1000))
        self.assertGreater(2 * sum(c * sine_moment(i) for i, c in enumerate(coeff)),
                           Fraction(11, 12) * Fraction(22, 7))

    def test_quadrature_from_lagrange_polynomials(self):
        nodes = [Fraction(t, 100) for t in (36, 37, 74, 76, 97, 98)]
        weights = []
        for x in nodes:
            # Interpolate P(t)/t in t^2, then integrate its five-degree basis exactly.
            basis = [Fraction(1)]
            for y in nodes:
                if y != x:
                    basis = [a - y*y*b for a, b in zip([0] + basis, basis + [0])]
            normalization = x * prod(x*x - y*y for y in nodes if y != x)
            weights.append(sum(c * sine_moment(i) for i, c in enumerate(basis)) / normalization)
        self.assertTrue(all(w > 0 for w in weights))
        for i in range(6):
            self.assertEqual(sum(w * x**(2*i+1) for w, x in zip(weights, nodes)), sine_moment(i))
        self.assertLess(2 * sum(weights), Fraction(11, 12) * Fraction(314, 100))

    def test_changing_rows_at_211(self):
        width = 211
        first, second = (1, 8), (2, 4)
        self.assertEqual(prod(first), prod(second))
        for cutoff, expected in ((13, True), (15, False)):
            modes = range(-cutoff, cutoff + 1, 2)
            left = {(first[0]*i + first[1]*j) % width for i in modes for j in modes}
            right = {(-second[0]*i - second[1]*j) % width for i in modes for j in modes}
            self.assertEqual(left.isdisjoint(right), expected)
        differences = [j for j in range(1, width//2 + 1)
                       if (sum(j*a % width for a in first) - sum(j*a % width for a in second)) % 2]
        self.assertEqual(len(differences), 52)
        self.assertEqual(sum(j <= (width+2)//3 for j in differences), 35)
