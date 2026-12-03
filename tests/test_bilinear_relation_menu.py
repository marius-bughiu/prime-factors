"""Finite projective controls for the intersection of two bilinear relations."""

from collections import Counter
from itertools import combinations, product
import unittest


def value(f, x, y):
    a, b, c, d = f
    return a + b * x * y + c * x + d * y


def resultant(f, g):
    a, b, c, d = f
    aa, bb, cc, dd = g
    return a * dd - aa * d, a * bb + c * dd - aa * b - cc * d, c * bb - cc * b


def transpose(f):
    a, b, c, d = f
    return a, b, d, c


def discriminant(coefficients):
    a, b, c = coefficients
    return b * b - 4 * a * c


def solutions(f, prime):
    return {(x, y) for x, y in product(range(prime), repeat=2) if value(f, x, y) % prime == 0}


class BilinearRelationMenu(unittest.TestCase):
    def census(self, prime, rows):
        zeros = {f: solutions(f, prime) for f in rows}
        squares = {i * i % prime for i in range(prime)}
        counts = Counter()
        for f, g in combinations(rows, 2):
            common = zeros[f] & zeros[g]
            vertical = len(common) == prime and len({x for x, y in common}) == 1
            horizontal = len(common) == prime and len({y for x, y in common}) == 1
            if vertical:
                counts["vertical"] += 1
            elif horizontal:
                counts["horizontal"] += 1
            else:
                self.assertLessEqual(len(common), 2)
                counts[len(common)] += 1
            px = resultant(f, g)
            py = resultant(transpose(f), transpose(g))
            delta = discriminant(px)
            self.assertEqual(delta, discriminant(py))
            if px[2] % prime and py[2] % prime:
                residue = delta % prime
                expected = 1 if residue == 0 else 2 if residue in squares else 0
                self.assertEqual(len(common), expected)
            for coefficients, axis, ruling in [
                (px, 0, horizontal),
                (py, 1, vertical),
            ]:
                a, b, c = coefficients
                for z in common:
                    self.assertEqual((a + b * z[axis] + c * z[axis] ** 2) % prime, 0)
                if f[1]:
                    self.assertEqual(all(v % prime == 0 for v in coefficients), ruling)
        return counts

    def test_complete_projective_coefficients_mod_three(self):
        rows = [f for f in product(range(3), repeat=4) if next((c for c in f if c), 0) == 1]
        self.assertEqual(len(rows), 40)
        self.assertEqual(
            self.census(3, rows), {0: 258, 1: 378, 2: 108, "vertical": 18, "horizontal": 18}
        )

    def test_projective_nonzero_coefficients_mod_five(self):
        rows = [(1,) + others for others in product(range(1, 5), repeat=3)]
        self.assertEqual(
            self.census(5, rows), {0: 560, 1: 848, 2: 560, "vertical": 24, "horizontal": 24}
        )

    def test_two_isolated_small_odd_rows(self):
        p = 29
        f, g = (1, -3, -3, -3), (1, -3, 1, 3)
        common = solutions(f, p) & solutions(g, p)
        self.assertEqual(common, {(4, 7), (11, 12)})
        small = {a * pow(b, -1, p) % p for a, b in product(range(-3, 4), repeat=2) if b}
        self.assertTrue(all(x not in small and y not in small for x, y in common))
        for coefficients in (resultant(f, g), resultant(transpose(f), transpose(g))):
            self.assertTrue(all(c % 2 == 0 for c in coefficients))
            self.assertTrue(all(abs(c // 2) <= cap for c, cap in zip(coefficients, (9, 18, 9))))

    def test_ruling_cut_and_modular_rank_loss(self):
        p = 29
        f, g, h = (1, 1, 1, 1), (1, -1, 1, -1), (1, 3, -1, 1)
        line = solutions(f, p) & solutions(g, p)
        self.assertEqual(line, {(p - 1, y) for y in range(p)})
        self.assertEqual(line & solutions(h, p), {(p - 1, 1)})
        # Modulo two every odd coefficient vector gives the same row.
        self.assertEqual(tuple(a % 2 for a in f), tuple(b % 2 for b in g))
        self.assertNotEqual(f[0] * g[1], f[1] * g[0])
        first, second = (1, 3, 1, 3), (3, -1, 3, -1)
        self.assertNotEqual(first[0] * second[1], first[1] * second[0])
        self.assertTrue(all((3 * a - b) % 5 == 0 for a, b in zip(first, second)))


if __name__ == "__main__":
    unittest.main()
