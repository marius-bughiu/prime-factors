"""Recover the final nonzero difference from public product-index values."""

from math import comb, gcd, isqrt
import unittest


def observations(n, start, count):
    h = (n-1)//2
    terms = [(3*i-2*h, comb(h, i)*comb(3*i, 2*h) % n)
             for i in range((2*h+2)//3, h+1)]
    return [sum(c*pow(t, j, n) for j, c in terms) % n for t in range(start, start+count)]


def differences(row, n):
    while row:
        yield row[0]
        row = [(b-a) % n for a, b in zip(row, row[1:])]


def candidates(n, d):
    return (2*d+1, (isqrt(d*d+4*n)-d)//2,
            (isqrt((d+1)**2+8*n)-d-1)//2)


def possible(n, d, prime):
    return [x for x in range(prime) if
            (x-2*d-1)*(x*x+d*x-n)*(x*x+(d+1)*x-2*n) % prime == 0]


class CubicHasseDegreeDecoderTests(unittest.TestCase):
    def test_degree_and_three_decoders_at_distinct_starts(self):
        # Each inverse is the only one yielding the inert prime on one row.
        for p, q, d, slot in ((11, 19, 5, 0), (17, 19, 2, 1), (53, 31, 8, 2),
                              (41, 67, 20, 0)):
            n = p*q
            for start in (-3, 0, 7):
                values = list(differences(observations(n, start, (isqrt(48*n+1)-5)//12+1), n))
                observed = max(i for i, v in enumerate(values) if v)
                self.assertEqual(observed, d)
                self.assertEqual(gcd(n, values[d]), p)
                self.assertEqual(candidates(n, observed)[slot], p)
                self.assertEqual(candidates(n, observed).count(p), 1)
            if n == 2747:
                self.assertEqual((values[d], candidates(n, d)), (2173, (41, 43, 64)))

    def test_one_residue_and_modular_bound(self):
        for p in (5, 11, 17, 23, 29, 41, 47):
            for q in (7, 13, 19, 31, 37, 43):
                if p >= 2*q:
                    continue
                n = p*q
                d = min((p-1)//2, q-p if p < q else 2*q-p-1)
                for ell in (2, 3, 5, 7, 11, 17, 29, 43):
                    mask = possible(n % ell, d % ell, ell)
                    self.assertLessEqual(len(mask), 5)
                    self.assertIn(p % ell, mask)
        self.assertEqual(possible(2747, 20, 17), [2, 7, 12])
