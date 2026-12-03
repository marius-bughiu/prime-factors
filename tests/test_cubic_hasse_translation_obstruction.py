"""Exhaust all short Weierstrass models in four small prime fields."""

import math
import unittest


def central(rows, half, modulus):
    coefficients = [1]
    degree = 2 * half
    for _ in range(half):
        nxt = [0] * min(degree + 1, len(coefficients) + 3)
        for i, coefficient in enumerate(coefficients):
            for j, value in enumerate(rows):
                if i + j < len(nxt):
                    nxt[i + j] += coefficient * value
        coefficients = [value % modulus for value in nxt]
    return coefficients[degree]


def values(a, b, half, modulus):
    return [
        central((c**3 + a*c + b, 3*c*c + a, 3*c, 1), half, modulus)
        for c in range(modulus)
    ]


class CubicHasseTranslationObstructionTests(unittest.TestCase):
    def test_complete_small_fields(self):
        for modulus in (5, 7, 11, 13):
            for index in (5, 7, 11, 13, 17, 19, 23):
                half = (index - 1) // 2
                if index == modulus or half >= modulus:
                    continue
                for a in range(modulus):
                    for b in range(modulus):
                        actual = values(a, b, half, modulus)
                        triple = a == b == 0
                        expected = triple and math.comb(3*half, 2*half) % modulus == 0
                        self.assertEqual(not any(actual), expected, (modulus, index, a, b))

    def test_own_prime_and_singular_controls(self):
        # y²=x³−x is supersingular at 7. The own-index shift vanishes
        # at every translation while the other half-prime index survives.
        self.assertEqual(values(-1, 0, 3, 7), [0]*7)
        self.assertNotEqual(values(-1, 0, 5, 7), [0]*7)
        self.assertEqual(values(0, 0, 5, 13), [0]*13)
        # x³−3x+2 = (x−1)²(x+2). At its double root the coefficient is 3⁵.
        self.assertEqual(values(-3, 2, 5, 13)[1], 3**5 % 13)


if __name__ == "__main__":
    unittest.main()
