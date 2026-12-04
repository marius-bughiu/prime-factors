"""Evaluate the short-repeat bound on synthetic moduli and exhaust a small control."""

from itertools import combinations
from math import gcd
import unittest


def constructed_pair():
    r, s = 21*2**128 + 1, 111*2**128 + 1
    a = 2**600*r
    modulus = a*s
    origin = 1 + a*((-2*pow(a, -1, s)) % s)
    primes = []
    for h, offset in ((13, 614), (15, 553)):
        lower = h*2**1020
        start = (lower-origin+modulus-1)//modulus
        primes.append(origin + (start+offset)*modulus)
    return r, s, *primes


def short_control(x, n):
    y = (x*x-2) % n
    return (x, y, (y*y-2) % n)


class ChebyshevLargeSeedObstructionTests(unittest.TestCase):
    def test_exact_small_local_union_and_actual_proper_splits(self):
        p, q, r, s = 43, 197, 7, 11
        for ell in (p, q):
            self.assertEqual(((ell-1) % r, (ell+1) % s), (0, 0))
            count = sum(len(set(short_control(x, ell))) < 3 for x in range(ell))
            self.assertEqual(count, 4)
            self.assertLessEqual(2*count, (ell-1)//r + (ell+1)//s)
        for v in (r, s):
            self.assertTrue(all(pow(2, t, v) not in (1, v-1) for t in (1, 2)))
        n = p*q
        either = proper = 0
        for x in range(n):
            history = short_control(x, n)
            gcds = [gcd(a-b, n) for a, b in combinations(history, 2)]
            either += any(g > 1 for g in gcds)
            proper += any(1 < g < n for g in gcds)
        self.assertEqual(either, n-(p-4)*(q-4))
        self.assertEqual((either, proper), (944, 936))

    def test_local_upper_bound_can_be_attained(self):
        p, r, s = 67, 11, 17
        self.assertTrue(all(pow(2, t, u) not in (1, u-1) for u in (r, s) for t in (1, 2, 3)))
        returning = []
        for x in range(p):
            xs = list(short_control(x, p))
            xs.append((xs[-1]**2-2) % p)
            if len(set(xs)) != len(xs):
                returning.append(x)
        self.assertEqual(returning, [0, 1, 2, 65, 66])
        self.assertEqual(2*len(returning), (p-1)//r + (p+1)//s)

    def test_two_large_certificates_and_integer_probability_bound(self):
        r, s, p, q = constructed_pair()
        self.assertEqual((p.bit_length(), q.bit_length(), (p*q).bit_length()), (1024, 1024, 2048))
        for ell, witness in ((p, 3), (q, 7)):
            quotient, remainder = divmod(ell-1, 2**600)
            self.assertEqual(remainder, 0)
            self.assertTrue(0 < quotient < 2**600)
            self.assertEqual(pow(witness, (ell-1)//2, ell), ell-1)
            self.assertEqual(((ell-1) % r, (ell+1) % s), (0, 0))
        for k, v in ((21, r), (111, s)):
            self.assertEqual(pow(2, k*2**126, v), v-1)
        twice = q*((p-1)//r + (p+1)//s) + p*((q-1)//r + (q+1)//s)
        self.assertLess(2**132*twice, 2*p*q)
        self.assertGreaterEqual(2**133*twice, 2*p*q)
        self.assertLess(10**12, 2**126)


if __name__ == "__main__":
    unittest.main()
