"""Direct product-index readings of F=X(X^m+1), independent of local factors."""

from math import comb, isqrt
import unittest


def readings(m, n, start=0):
    """Expand F^H before translation, then extract [X^(n-1)] after translation."""
    center = n - 1
    exponent = center // m
    first = max(0, (center - exponent + m - 1) // m)
    terms = []
    for j in range(first, exponent + 1):
        i = exponent + m * j
        coefficient = comb(exponent, j) * comb(i, center) % n
        terms.append((i - center, coefficient))
    cutoff = isqrt(2 * n) // m
    values = [sum(a * pow(t, power, n) for power, a in terms) % n
              for t in range(start, start + cutoff + 1)]
    return values, len(terms)


def difference_column(values, n):
    column = []
    while values:
        column.append(values[0])
        values = [(b - a) % n for a, b in zip(values, values[1:])]
    return column


def degree(column):
    return max((i for i, x in enumerate(column) if x), default=None)


def candidates(m, n, order):
    gap = order + (-order) % m
    weighted_gap = order + (1 - order) % m
    return (m * order + 1, (isqrt(gap * gap + 4 * n) - gap) // 2,
            (isqrt(weighted_gap * weighted_gap + 8 * n) - weighted_gap) // 2)


def translated_power_coefficient(m, n, t):
    """Independent check: translate the base first and multiply polynomials mod n."""
    base = [comb(m + 1, j) * t**(m + 1 - j) % n for j in range(m + 2)]
    base[0] += t
    base[1] += 1
    power = [1]
    for _ in range((n - 1) // m):
        product = [0] * min(n, len(power) + len(base) - 1)
        for i, a in enumerate(power):
            for j, b in enumerate(base):
                if i + j >= n:
                    break
                product[i + j] = (product[i + j] + a * b) % n
        power = product
    return power[n - 1]


class ResidueAlignedDegreeTests(unittest.TestCase):
    def test_quartic_attains_two_missing_positions_on_a_prime_pair(self):
        m, n = 3, 4891
        values, count = readings(m, n)
        column = difference_column(values, n)
        self.assertEqual((len(values), count), (33, 544))
        self.assertEqual(column[:5], [0, 402, 2077, 2546, 67])
        self.assertEqual(column[5:], [0] * 28)
        self.assertEqual(candidates(m, n, degree(column)), (13, 67, 96))
        self.assertEqual(n, 67 * 73)
        self.assertEqual(73 - 67 - degree(column), m - 1)
        self.assertEqual([x for x in candidates(m, n, degree(column)) if n % x == 0], [67])
        # Direct odd divisors 1 mod m within the balanced smaller-factor interval.
        trial = [x for x in range(isqrt(n // 2) + 1, isqrt(n) + 1) if x % m == 1 and x % 2]
        self.assertEqual(trial, [55, 61, 67])

    def test_quintic_ordinary_and_weighted_branches(self):
        for n, cap, order, expected, winner in (
                (11413, 12, 9, (37, 101, 146), 101),
                (493, 5, 3, (13, 20, 29), 29)):
            with self.subTest(n=n):
                values, _ = readings(4, n)
                self.assertEqual(degree(difference_column(values, n)), order)
                self.assertEqual(candidates(4, n, order), expected)
                self.assertEqual([x for x in expected if n % x == 0], [winner])
                remaining = n // winner
                self.assertEqual((winner % 4, remaining % 4), (1, 1))
                actual_gap = remaining - winner if winner < remaining else 2 * remaining - winner
                self.assertEqual(actual_gap, cap)

    def test_unavailable_and_unpromised_observations(self):
        values, _ = readings(3, 91)
        self.assertEqual(91, 7 * 13)
        self.assertEqual(values, [0] * 5)
        self.assertIsNone(degree(difference_column(values, 91)))

        n = 667
        self.assertEqual((n, n % 3), (23 * 29, 1))
        self.assertEqual((23 % 3, 29 % 3), (2, 2))
        values, _ = readings(3, n)
        order = degree(difference_column(values, n))
        self.assertEqual(order, 9)
        self.assertEqual(candidates(3, n, order), (28, 21, 31))
        self.assertTrue(all(n % x for x in candidates(3, n, order)))

        # F=X^m gives a constant-one word for N≡1 mod m. Degree m+1 matters.
        n = 4891
        values = [1] * (isqrt(2 * n) // 3 + 1)
        self.assertEqual(degree(difference_column(values, n)), 0)
        self.assertTrue(all(x <= 1 or n % x for x in candidates(3, n, 0)))

    def test_dense_translation_agrees_with_the_sparse_acquisition(self):
        for m, n, t in ((3, 91, -2), (4, 493, 2), (3, 667, -1)):
            with self.subTest(m=m, n=n, t=t):
                values, _ = readings(m, n, t)
                self.assertEqual(values[0], translated_power_coefficient(m, n, t))


if __name__ == '__main__':
    unittest.main()
