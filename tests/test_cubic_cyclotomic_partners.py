"""Finite incidence checks for the two cyclotomic obstructions to a cubic permutation."""

import unittest
from itertools import combinations
from math import isqrt, lcm, gcd


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def envelope(p):
    return lcm(p*p - 1, p*p + p + 1)


class CubicCyclotomicPartnersTests(unittest.TestCase):
    def test_two_directions_and_local_degree(self):
        for bits in range(4, 12):
            lower = 1 << (bits - 1)
            primes = [p for p in range(lower, 2*lower) if prime(p)]
            neighbors = {p: set() for p in primes}
            exceptional = 0
            for p, q in combinations(primes, 2):
                at_p = (p*p + p + 1) % q == 0
                at_q = (q*q + q + 1) % p == 0
                self.assertEqual(gcd(q, envelope(p)) != 1, at_p)
                self.assertEqual(gcd(p, envelope(q)) != 1, at_q)
                self.assertFalse(at_p and at_q)
                gap = q-p
                if gap*gap + gap + 1 < p:
                    self.assertFalse(at_p or at_q)
                if p*q >= 2*lower*lower:
                    exceptional += at_p or at_q
                    if at_p:
                        neighbors[q].add(p)
                    if at_q:
                        neighbors[p].add(q)
            self.assertEqual(sum(map(len, neighbors.values())), exceptional)
            self.assertTrue(all(len(partners) <= 2 for partners in neighbors.values()))

    def test_sharp_local_degree_and_width_hypothesis(self):
        r = 84673
        a, b = 126757, 127261
        for t in (a, b):
            self.assertTrue(prime(r) and prime(t))
            self.assertEqual((r.bit_length(), t.bit_length(), (r*t).bit_length()), (17, 17, 34))
            self.assertEqual((t*t+t+1) % r, 0)
        self.assertEqual(a+b+1, 3*r)
        self.assertEqual((13*13+13+1) % 3, 0)
        self.assertEqual((3*3+3+1) % 13, 0)

    def test_partner_orientations(self):
        p = 5749
        for q, at_p, at_q in ((6079, False, True), (6373, True, False)):
            self.assertTrue(prime(p) and prime(q))
            self.assertEqual((p*q).bit_length(), 26)
            self.assertEqual(((p*p+p+1) % q == 0, (q*q+q+1) % p == 0), (at_p, at_q))
