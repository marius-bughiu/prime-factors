"""Compare cubic power sums computed by recurrence and by matrix powering."""
import math
import unittest


def linear_reading(r, s, index, modulus):
    a, b, c = 3, r, r*r - 2*s
    for _ in range(index):
        a, b, c = b, c, (r*c - s*b + a) % modulus
    return a % modulus


def matrix_reading(r, s, index, modulus):
    def mul(a, b):
        return [[sum(x*y for x, y in zip(row, col)) % modulus
                 for col in zip(*b)] for row in a]

    base = [[0, 0, 1], [1, 0, -s], [0, 1, r]]
    result = [[int(i == j) for j in range(3)] for i in range(3)]
    while index:
        if index % 2:
            result = mul(result, base)
        base = mul(base, base)
        index //= 2
    return sum(result[i][i] for i in range(3)) % modulus


class CubicPartnerTests(unittest.TestCase):
    def test_selected_central_residues(self):
        for r, s, p, q, a, b, first, second in (
            (0, -1, 37, 59, 259, 1606, 37, 1),
            (0, -1, 19, 29, 383, 531, 1, 19),
            (-4, 3, 107, 109, 2243, 10903, 107, 109),
            (-2, -1, 181, 199, 32216, 24977, 181, 181),
        ):
            n = p*q
            for u, v, answer, expected_gcd in ((r, s, a, first), (s, r, b, second)):
                self.assertEqual(matrix_reading(u, v, n, n), answer)
                self.assertEqual(linear_reading(u, v, n, n), answer)
                self.assertEqual(math.gcd(answer-u, n), expected_gcd)
                self.assertEqual(linear_reading(u, v, q, p), answer % p)
                self.assertEqual(linear_reading(u, v, p, q), answer % q)

    def test_partner_projection_all_small_traces(self):
        for p, q in ((2, 3), (3, 7), (5, 11), (11, 13)):
            for r in range(p):
                for s in range(p):
                    for k in (0, 1, 2, 4):
                        self.assertEqual(linear_reading(r, s, p*q*k, p),
                                         linear_reading(r, s, q*k, p))
