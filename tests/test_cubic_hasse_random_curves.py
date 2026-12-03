"""Finite controls for uniform short models and rational supersingular j-values."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt
import unittest


def squares(p):
    chi = [-1]*p
    chi[0] = 0
    for i in range(1, p):
        chi[i*i % p] = 1
    return chi


def trace(p, a, b, chi):
    return -sum(chi[(x**3+a*x+b) % p] for x in range(p))


def hasse(p, a, b):
    h = (p-1)//2
    return sum(comb(h, i)*comb(i, 3*i-h)*pow(a, 3*i-h, p)*pow(b, h-2*i, p)
               for i in range((h+2)//3, h//2+1)) % p


def field_class_number(p):
    """Primitive reduced positive forms, counting boundary representatives once."""
    d = p if p % 4 == 3 else 4*p
    count = 0
    for a in range(1, isqrt(d//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b+d, 4*a)
            if rem or a > c or (b < 0 and (abs(b) == a or a == c)):
                continue
            count += gcd(gcd(a, abs(b)), c) == 1
    return count


def rational_ss(p):
    chi = squares(p)
    result = set()
    for j in range(p):
        if j == 0:
            a, b = 0, 1
        elif j == 1:
            a, b = 1, 0
        else:
            a = b = 27*j*pow(4*(1-j), -1, p) % p
        if not trace(p, a, b, chi):
            result.add(1728*j % p)
    return result


class RandomCurvesTests(unittest.TestCase):
    def test_curve_and_uniform_count_at_1591(self):
        p, q = 37, 43
        sp, sq = len(rational_ss(p)), len(rational_ss(q))
        self.assertEqual((sp, sq), (1, 2))
        self.assertEqual(sp*(q-sq) + (p-sp)*sq, 113)
        self.assertEqual((hasse(p, 1, 5), hasse(q, 1, 5)), (0, 7))

    def test_all_good_rows_and_exceptional_twists(self):
        for p in (5, 7, 11, 13, 17, 19, 23, 31):
            chi = squares(p)
            fibers, status = defaultdict(set), defaultdict(set)
            for a, b in product(range(p), repeat=2):
                delta = (4*a**3+27*b*b) % p
                if delta == 0:
                    continue
                j = 1728*4*a**3*pow(delta, -1, p) % p
                fibers[j].add((a, b))
                t = trace(p, a, b, chi)
                self.assertEqual(hasse(p, a, b), t % p)
                status[j].add(t == 0)
            self.assertEqual(Counter(map(len, fibers.values())), {p-1: p})
            self.assertTrue(all(len(v) == 1 for v in status.values()))
            self.assertEqual(rational_ss(p), {j for j, v in status.items() if True in v})
            for j, row, exponent in ((0, (0, 1), 6), (1728 % p, (1, 0), 4)):
                # Rational isomorphism coordinate changes a↦u⁴a, b↦u⁶b.
                a, b = row
                orbit = {(a*pow(u, 4, p) % p, b*pow(u, 6, p) % p) for u in range(1, p)}
                self.assertEqual(len(fibers[j]), len(orbit)*gcd(exponent, p-1))

    def test_characteristic_choice_in_class_number_formula(self):
        for p in (*[q for q in range(5, 150)
                    if all(q % k for k in range(2, isqrt(q)+1))], 269, 509):
            h = field_class_number(p)
            expected = h//2 if p % 4 == 1 else (2*h if p % 8 == 3 else h)
            roots = rational_ss(p)
            self.assertEqual(len(roots), expected)
            self.assertEqual(0 in roots, p % 3 == 2)
            self.assertEqual(1728 % p in roots, p % 4 == 3)
            self.assertTrue(0 < len(roots) < p)

    def test_crt_count_and_cm_menu_collision(self):
        p, q = 5, 7
        total = split = 0
        for a, b in product(range(p*q), repeat=2):
            if gcd(4*a**3+27*b*b, p*q) != 1:
                continue
            total += 1
            split += (hasse(p, a, b) == 0) != (hasse(q, a, b) == 0)
        self.assertEqual((total, split), (840, 240))
        p, q = 269, 509
        s, t = len(rational_ss(p)), len(rational_ss(q))
        self.assertEqual((s, t), (11, 15))
        self.assertEqual((trace(p, 1, 5, squares(p)), trace(q, 1, 5, squares(q))), (0, 10))
        self.assertEqual(Fraction(s, p)+Fraction(t, q)-2*Fraction(s*t, p*q), Fraction(9304, 136921))
        self.assertEqual((p-1)*(q-1)*(s*(q-t)+(p-s)*t), 1266683776)
        self.assertEqual((isqrt(48*p*q+1)-5)//12+1, 214)
