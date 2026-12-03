"""Cross-check translated trace-three windows by evaluating actual integer Jacobi symbols."""

from collections import Counter
from fractions import Fraction
from math import gcd
import unittest

from tests.test_cubic_discriminant import discriminant, jacobi


def zero_marks(n):
    return [int(jacobi(discriminant(3, t), n) == 0) for t in range(n)]


def histogram(marks, length):
    n = len(marks)
    total = sum(marks[j % n] for j in range(length))
    counts = Counter()
    for t, mark in enumerate(marks):
        counts[total] += 1
        total += marks[(t + length) % n] - mark
    return counts


def local_lag_size(p, lag):
    shift = 4 * lag % p
    if shift == 0:
        return 2
    if shift in (27 % p, -27 % p):
        return 3
    return 4


class CubicDiscriminantWindowTests(unittest.TestCase):
    def test_short_law_and_shifted_square_error(self):
        for p, q in ((31, 37), (43, 47), (53, 61), (83, 137)):
            n = p * q
            marks = zero_marks(n)
            for h in range(2 + (p - 28) // 4):
                counts = histogram(marks, h)
                zero = (p - 2*h) * (q - 2*h)
                two = 4*h*(h-1)
                self.assertEqual(counts, +Counter({0: zero, 1: n-zero-two, 2: two}))
                mean = Fraction(2*h*(p+q-2), n)
                self.assertEqual(sum(k*count for k, count in counts.items()), n*mean)
                variance = mean + Fraction(8*h*(h-1), n) - mean**2
                for c in (0, mean, Fraction(2, 3)):
                    squared_error = sum((k-c)**2 * count for k, count in counts.items())
                    self.assertEqual(squared_error, n * (variance + (c-mean)**2))

    def test_equal_work_ordinary_intervals(self):
        for p, q in ((5, 7), (7, 11), (43, 47)):
            n = p*q
            marks = zero_marks(n)
            plain = [int(gcd(t, n) != 1) for t in range(n)]
            for h in range(p+2):
                count = histogram(marks, h)[0]
                control = histogram(plain, 2*h)[0]
                self.assertEqual(control, max(0, p-2*h)*max(0, q-2*h))
                self.assertGreaterEqual(count, control)
                if 4*max(0, h-1)+27 < p:
                    self.assertEqual(count, control)
            if p == 43:
                self.assertEqual(histogram(marks, 4), Counter({0: 1365, 1: 608, 2: 48}))
                self.assertEqual(histogram(plain, 8), Counter({0: 1365, 1: 600, 2: 56}))
                self.assertEqual((histogram(marks, 5)[0], histogram(plain, 10)[0]), (1258, 1221))

    def test_lag_covariance_and_irregular_positions(self):
        for p, q in ((5, 7), (7, 11), (43, 47)):
            n = p*q
            marks = zero_marks(n)
            miss = Fraction((p-2)*(q-2), n)
            lags = range(n) if n < 100 else (0, 1, 4, 5, p, q, n-1, n)
            for d in lags:
                joined = sum((1-value)*(1-marks[(t+d) % n]) for t, value in enumerate(marks))
                self.assertEqual(joined, (p-local_lag_size(p, d))*(q-local_lag_size(q, d)))
                both_zero = sum(value*marks[(t+d) % n] for t, value in enumerate(marks))
                self.assertEqual(Fraction(both_zero, n)-(1-miss)**2, Fraction(joined, n)-miss**2)
            for h in (0, 1, 4, 8, p+1):
                counts = histogram(marks, h)
                mean = h*(1-miss)
                observed = sum((k-mean)**2*count for k, count in counts.items())/n
                def covariance(d):
                    joined = (p-local_lag_size(p, d))*(q-local_lag_size(q, d))
                    return Fraction(joined, n)-miss**2
                predicted = h*covariance(0)+2*sum((h-d)*covariance(d) for d in range(1, h))
                self.assertEqual(observed, predicted)
            for sites in ((), (3,), (0, 1, 4, 5), (3, 10, 10, 57, 91)):
                observed = sum(all(marks[(t+j) % n] == 0 for j in sites) for t in range(n))
                def remaining(prime):
                    return prime-len({(4*j+b) % prime for j in sites for b in (0, 27)})
                self.assertEqual(observed, remaining(p)*remaining(q))
