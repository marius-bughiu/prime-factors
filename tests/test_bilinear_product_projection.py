"""Direct finite-field controls for the product projection of a relation pair."""

from itertools import combinations, product
import unittest


def projection(f, g, scale=1):
    def minor(i, j):
        value = f[i] * g[j] - f[j] * g[i]
        if value % scale:
            raise ValueError("minor is not divisible by scale")
        return value // scale

    m = minor(2, 3)
    x, u = minor(3, 0), minor(3, 1)
    y, v = minor(0, 2), minor(1, 2)
    return m, (x, u), (y, v), (x * y, x * v + y * u - m * m, u * v)


def roots_of_relations(rows, p):
    return {
        f: {(x, y) for x, y in product(range(p), repeat=2)
            if (f[0] + f[1] * x * y + f[2] * x + f[3] * y) % p == 0}
        for f in rows
    }


class BilinearProductProjection(unittest.TestCase):
    def compare_rows(self, prime, rows):
        p = prime
        squares = {i * i % p for i in range(p)}
        zeros = roots_of_relations(rows, p)
        for f, g in combinations(rows, 2):
            m, (x0, x1), (y0, y1), (c, b, a) = projection(f, g)
            common = zeros[f] & zeros[g]
            products = {x * y % p for x, y in common}
            if m % p:
                for t in range(p):
                    predicted = (c + b * t + a * t * t) % p == 0
                    self.assertEqual(predicted, t in products)
                    if predicted:
                        inv = pow(m, -1, p)
                        self.assertIn(((x0 + x1 * t) * inv % p, (y0 + y1 * t) * inv % p), common)
                if not any(coefficient % p for coefficient in (c, b, a)):
                    self.assertEqual(len(common), p)
                    self.assertTrue(len({x for x, y in common}) == 1 or len({y for x, y in common}) == 1)
            elif f[2] and f[3]:
                for t in range(1, p):
                    delta = (f[0] + f[1] * t) ** 2 - 4 * f[2] * f[3] * t
                    predicted = (x0 + x1 * t) % p == 0 and delta % p in squares
                    self.assertEqual(predicted, t in products)
            selected = (c, b, a) if m % p else (
                (x0, x1, 0) if x0 % p or x1 % p else (y0, y1, 0)
            )
            if not any(v % p for v in selected):
                continue
            c, b, a = selected
            for n in range(1, p):
                possible = {s for s in range(p) if (c * s**4 + b * n * s**2 + a * n**2) % p == 0}
                actual = {s for s in range(1, p) if n * pow(s, -2, p) % p in products}
                self.assertLessEqual(len(possible), 4)
                self.assertTrue(actual <= possible)
                if m % p:
                    self.assertEqual(possible - {0}, actual)

    def test_projective_rows(self):
        three = [f for f in product(range(3), repeat=4) if next((v for v in f if v), 0) == 1]
        self.assertEqual(len(three), 40)
        self.compare_rows(3, three)
        five = [(1,) + row for row in product(range(1, 5), repeat=3)]
        self.compare_rows(5, five)

    def test_four_endings_and_plausible_but_empty_singular_slice(self):
        p = 29
        f, g = (1, -3, -3, -3), (1, -3, 1, 3)
        m, x, y, coeffs = projection(f, g, scale=2)
        self.assertEqual((m, x, y, coeffs), (-3, (-3, 9), (2, -6), (-6, 27, -54)))
        c, b, a = coeffs
        self.assertEqual([s for s in range(p) if (c * s**4 + b * s**2 + a) % p == 0], [7, 12, 17, 22])
        self.compare_rows(p, [f, g])

        f, g = (1, 3, 1, 1), (-3, -1, -1, -1)
        m, (x0, x1), _, _ = projection(f, g, scale=2)
        self.assertEqual((m, x0, x1), (0, -1, 1))
        self.assertEqual((f[0] + f[1])**2 - 4 * f[2] * f[3], 12)
        self.assertNotIn(12, {i * i % p for i in range(p)})
        self.compare_rows(p, [f, g])


if __name__ == "__main__":
    unittest.main()
