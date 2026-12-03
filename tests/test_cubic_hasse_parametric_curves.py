"""Finite parameter counts for rational j-maps, bad specializations and Legendre."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt
import unittest


def symbols(p):
    chi = [-1]*p
    chi[0] = 0
    for i in range(1, p):
        chi[i*i % p] = 1
    return chi


def legendre(p):
    chi = symbols(p)
    return {t for t in range(2, p)
            if sum(chi[(x*(x-1)*(x-t)) % p] for x in range(p)) == 0}


def class_number(p):
    """Primitive reduced forms at discriminant -p, p=3 mod 4."""
    count = 0
    for a in range(1, isqrt(p//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b+p, 4*a)
            if rem or a > c or (b < 0 and (abs(b) == a or a == c)):
                continue
            count += gcd(gcd(a, abs(b)), c) == 1
    return count


def degree_two_sample(p, b):
    chi = symbols(p)
    status = {}
    fiber = Counter()
    for t in range(p):
        delta = (4+27*(b*t)**2) % p
        if not delta:
            continue
        z = 4*pow(delta, -1, p) % p
        status[t] = sum(chi[(x**3+x+b*t) % p] for x in range(p)) == 0
        fiber[z] += 1
    return status, fiber


def minor_content(f, g):
    return gcd(*(f[i]*g[j]-f[j]*g[i] for i, j in combinations(range(len(f)), 2)))


class ParametricCurvesTests(unittest.TestCase):
    def test_constant_specialization_and_actual_crt(self):
        # y^2=x^3+x+5t, normalized j(t)=4/(4+675t^2).
        self.assertEqual(minor_content([4, 0, 0], [4, 0, 675]), 2700)
        self.assertEqual(gcd(5*7, 2700), 5)
        left, fibers = degree_two_sample(5, 5)
        right, other_fibers = degree_two_sample(7, 5)
        self.assertEqual(fibers, {1: 5})
        self.assertLessEqual(max(other_fibers.values()), 2)
        good = [t for t in range(35) if t % 5 in left and t % 7 in right]
        separated = [t for t in good if left[t % 5] != right[t % 7]]
        self.assertEqual((len(good), len(separated)), (25, 5))
        self.assertEqual(Fraction(len(separated), len(good)), Fraction(1, 5))

    def test_legendre_rational_parameters(self):
        for p in (*[q for q in range(5, 100)
                    if all(q % k for k in range(2, isqrt(q)+1))], 269, 509):
            zeros = legendre(p)
            h = (p-1)//2
            # Compute the Deuring polynomial independently by squared binomials.
            coeff = [comb(h, i)**2 % p for i in range(h+1)]
            roots = {t for t in range(p)
                     if sum(c*pow(t, i, p) for i, c in enumerate(coeff)) % p == 0}
            self.assertEqual(roots, zeros)
            self.assertEqual(len(zeros), 0 if p % 4 == 1 else 3*class_number(p))
        self.assertEqual((len(legendre(5)), len(legendre(7))), (0, 3))
        self.assertEqual((len(legendre(269)), len(legendre(509))), (0, 0))

    def test_every_split_cubic_in_small_one_mod_four_fields(self):
        for p in (5, 13, 17, 29):
            chi = symbols(p)
            for a, b, c in combinations(range(p), 3):
                value = sum(chi[(x-a)*(x-b)*(x-c) % p] for x in range(p))
                self.assertEqual(value % 4, 2)
                self.assertNotEqual(value % p, 0)
                self.assertLessEqual(abs(value), p-3)

    def test_constant_as_function_vs_polynomial(self):
        # t^p-t over F_p is nonconstant as a polynomial but vanishes everywhere.
        p = 7
        f, g = [0]*(p+1), [0]*(p+1)
        f[p], f[1], g[0] = 1, -1, 1
        self.assertEqual(minor_content(f, g), 1)
        self.assertEqual({(pow(t, p, p)-t) % p for t in range(p)}, {0})
