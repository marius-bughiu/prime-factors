"""Small independent cell and finite-prime checks for supplied square waves."""

from fractions import Fraction
from itertools import combinations
from math import gcd
import unittest

from experiments.equal_product_wave_distances import row_distance


def sign(stretch, index):
    return 1 - 2 * ((index // stretch) % 2)


def triangle(stretch, shift):
    return sign(stretch, shift) * (1 - 2 * Fraction(shift % stretch, stretch))


def literal_distance(a, b, c, e):
    """Count floor signs in all half-open cells of the common product."""
    if a * b != c * e:
        raise ValueError("the two products must agree")
    length = 2 * a * b
    different = sum(
        (cell // a + cell // b + cell // c + cell // e) % 2
        for cell in range(length)
    )
    return Fraction(different, length)


def prime_grid_count(a, b, c, e, prime):
    """Actual modular parities at the nonzero sites of the first half-grid."""
    return sum(
        (j * a % prime + j * b % prime + j * c % prime + j * e % prime) % 2
        for j in range(1, (prime + 1) // 2)
    )


class EqualProductWaveBounds(unittest.TestCase):
    def test_exact_common_shift_correction(self):
        for h, k, v in [(1, 2, 5), (2, 3, 5), (3, 5, 6), (4, 7, 9)]:
            for shift in range(2 * v + 3):
                size = h * k * v
                raw = sum(
                    sign(h * v, i) * sign(h * v, i + shift)
                    * sign(k * v, i) * sign(k * v, i + shift)
                    for i in range(size)
                )
                q, remainder = divmod(shift, v)
                z = Fraction(remainder, v)
                correction = sign(h, q) * sign(k, q) * 4 * z * (1 - z) / (h * k)
                self.assertEqual(
                    Fraction(raw, size),
                    triangle(h * v, shift) * triangle(k * v, shift) + correction,
                )

    def test_reduced_parameter_census(self):
        parameters = [(a, b) for a, b in combinations(range(1, 8), 2) if gcd(a, b) == 1]
        total = 0
        shared = 0
        for h, k in parameters:
            for u, v in parameters:
                first, second = (h * u, k * v), (h * v, k * u)
                distance = literal_distance(*first, *second)
                self.assertEqual(distance, row_distance(first, second))
                self.assertGreaterEqual(distance, Fraction(1, 5))
                divisor = gcd(h * k, u * v)
                self.assertLessEqual(abs(1 - 2 * distance), Fraction(divisor % 2, divisor))
                shared += divisor > 1
                total += 1
        self.assertEqual((total, shared), (289, 207))

    def test_two_shared_primes_and_finite_grid(self):
        rows = (21, 75, 45, 35)
        self.assertEqual(literal_distance(*rows), Fraction(112, 225))
        self.assertEqual(
            [prime_grid_count(*rows, p) for p in (101, 1009, 65537)],
            [24, 252, 16318],
        )
        self.assertEqual(literal_distance(3, 15, 5, 9), Fraction(4, 9))
        self.assertEqual(prime_grid_count(3, 15, 5, 9, 17), 2)

    def test_full_odd_grid_rounding(self):
        for a, b, c, e in [(1, 4, 2, 2), (1, 12, 3, 4), (3, 15, 5, 9), (21, 75, 45, 35)]:
            cells = 2 * a * b
            differing_cells = cells * literal_distance(a, b, c, e)
            for width in (1, 3, 9, 15, 17, 51, 101, 1009):
                hits = 0
                for j in range(width):
                    i = cells * j // width
                    predicted = (i // a + i // b + i // c + i // e) % 2
                    site = 2 * j % width
                    observed = sum(site * x % width for x in (a, b, c, e)) % 2
                    self.assertEqual(observed, predicted)
                    hits += observed
                self.assertLessEqual(abs(cells * hits - width * differing_cells), cells * differing_cells)
                self.assertLessEqual(width, 5 * hits + cells)
                if width >= 6 * cells:
                    self.assertLessEqual(width, 6 * hits)

    def test_common_scale_and_nearby_queries(self):
        rows = (1, 12, 3, 4)
        self.assertEqual(literal_distance(*rows), Fraction(1, 3))
        self.assertEqual(literal_distance(*(5 * slope for slope in rows)), Fraction(1, 3))
        self.assertEqual(prime_grid_count(*rows, 17), 2)
        self.assertEqual(prime_grid_count(*rows, 1009), 168)


if __name__ == "__main__":
    unittest.main()
