"""Independent curve, trace and character checks over small finite fields."""

from fractions import Fraction
import unittest

from tests.test_cubic_discriminant import discriminant, jacobi


def bias(n, trace):
    return sum(jacobi(discriminant(trace, s), n) for s in range(n))


def rhs(r, x):
    return x**3+r*r*x*x-72*r*x-64*r**3-432


class CubicDiscriminantEllipticTests(unittest.TestCase):
    def test_curves_and_root_counts(self):
        for p in (5, 7, 11, 13, 17, 19, 23, 31):
            for r in range(p):
                total = bias(p, r)
                points = 1+sum((y*y-rhs(r, x)) % p == 0 for x in range(p) for y in range(p))
                self.assertEqual(points, p+1+total)
                moisio = 1+sum((y*y+r*x*y+y-x**3) % p == 0 for x in range(p) for y in range(p))
                self.assertEqual(points, moisio)
                singular = any(rhs(r, x) % p == 0 and
                               (3*x*x+2*r*r*x-72*r) % p == 0 for x in range(p))
                self.assertEqual(singular, (r**3-27) % p == 0)
                if singular:
                    self.assertEqual(total, -jacobi(-3, p))
                else:
                    self.assertEqual(points % 3, 0)
                irreducible = 0
                for s in range(p):
                    roots = [x for x in range(1, p) if (x**3-r*x*x+s*x-1) % p == 0]
                    irreducible += int(not roots)
                    triples = sum((x*y*(r-x-y)-1) % p == 0 and
                                  (x*y+(x+y)*(r-x-y)-s) % p == 0
                                  for x in roots for y in roots)
                    self.assertEqual(triples-2*len(roots)+1, jacobi(discriminant(r, s), p))
                self.assertEqual(points, 3*irreducible + int(singular))

    def test_rational_trace_menu(self):
        traces = {Fraction(a, b) for a in range(-65, 66) for b in range(1, 25)}
        integers = set()
        for r in traces-{3}:
            root = r*(r**3+216)/(r**3-27)
            if (root**3).denominator == 1:
                integers.add(r)
        self.assertEqual(integers, {0, -6})

    def test_actual_signed_readings_at_the_product(self):
        for p, q in ((5, 11), (7, 13), (11, 19), (7, 31), (13, 19)):
            n = p*q
            for r in (0, -6, 3, 1, 7, 15, 27):
                reading = bias(n, r)
                self.assertEqual(reading, bias(p, r)*bias(q, r))
                if (r**3-27) % n == 0:
                    self.assertEqual(reading, jacobi(-3, n))
                if (r**3-27) % p and (r**3-27) % q:
                    self.assertEqual((reading-n-1) % 3, (p+q) % 3)
            self.assertEqual(bias(n, -6), bias(n, 0))
            self.assertEqual(bias(n, 0) == 0, p % 3 == 2 or q % 3 == 2)
        self.assertEqual([bias(n, 0) for n in (55, 91, 247)], [0, -5, -35])
