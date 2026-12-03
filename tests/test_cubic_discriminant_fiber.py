"""Count actual coefficient rows, then compare with independent curve and CRT counts."""

from collections import Counter
from math import gcd, isqrt
import unittest

from tests.test_cubic_discriminant import discriminant, jacobi


def singular_sizes(p):
    return [sum(discriminant(r, s) % p == 0 for s in range(p)) for r in range(p)]


class CubicDiscriminantFiberTests(unittest.TestCase):
    def test_histogram_and_point_count(self):
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 67, 97):
            sizes = singular_sizes(p)
            histogram = Counter(sizes)
            points = 1 + sum((y*y - x**3 - 1) % p == 0 for x in range(p) for y in range(p))
            trace = p+1-points
            e = gcd(3, p-1)
            self.assertEqual(3*histogram[0], points)
            self.assertEqual(2*histogram[1], p-e+trace)
            self.assertEqual(histogram[2], e)
            self.assertEqual(6*histogram[3], p-2-3*e-trace)
            self.assertEqual(sum(histogram.values()), p)
            for r, count in enumerate(sizes):
                roots = {x for x in range(p) if (x**3-r*x+2) % p == 0}
                self.assertEqual(count, len(roots))
            if p % 3 == 2:
                self.assertEqual(trace, 0)
            else:
                candidates = [a for a in range(-isqrt(p), isqrt(p)+1)
                              if a % 3 == 1 and (p-a*a) % 3 == 0
                              and 3*isqrt((p-a*a)//3)**2 == p-a*a]
                self.assertEqual([trace], [2*a for a in candidates])
            if p >= 23:
                self.assertEqual(set(histogram), {0, 1, 2, 3})

    def test_all_joint_shapes_and_literal_row_zeros(self):
        for p, q in ((5, 7), (11, 17)):
            n = p*q
            left, right = singular_sizes(p), singular_sizes(q)
            pairs = Counter((left[r % p], right[r % q]) for r in range(n))
            for a in range(4):
                for b in range(4):
                    self.assertEqual(pairs[a, b], left.count(a)*right.count(b))
            for r in range(n):
                observed = sum(jacobi(discriminant(r, s), n) == 0 for s in range(n))
                a, b = left[r % p], right[r % q]
                self.assertEqual(observed, q*a+p*b-a*b)
            if (p, q) == (11, 17):
                self.assertEqual(len(pairs), 16)

    def test_three_separates_signed_and_zero_aggregates(self):
        self.assertEqual(singular_sizes(2), [0, 1])
        self.assertEqual(singular_sizes(3), [1, 0, 1])
        for p, q in ((3, 5), (7, 11), (11, 17), (13, 19)):
            n = p*q
            signs = Counter(jacobi(discriminant(3, s), n) for s in range(n))
            self.assertEqual(signs[1]-signs[-1], jacobi(-3, n))
            self.assertEqual(signs[0], q+4 if p == 3 else 2*(p+q)-4)
            if n == 187:
                self.assertEqual(signs, {0: 52, 1: 68, -1: 67})


if __name__ == "__main__":
    unittest.main()
