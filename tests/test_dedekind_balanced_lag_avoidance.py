"""Direct controls for short mixed Dedekind lags at equal factor widths."""

from math import gcd, isqrt, prod
import unittest

from test_dedekind_lag_counts import direct_lags, legendre


class DedekindBalancedLagAvoidanceTests(unittest.TestCase):
    def test_exact_scores_on_an_equal_width_pair(self):
        p, q = 151, 179
        self.assertEqual(p.bit_length(), q.bit_length())
        fractional, equal = direct_lags(p*q)
        self.assertEqual((min(fractional), fractional[755], equal[755]), (5*p, 296, 92))
        for divisor, other in ((p, q), (q, p)):
            symbols = [legendre((k*divisor)**2 + 4, other) for k in range(1, 6)]
            self.assertEqual(symbols, [-1]*4 + [1])

    def test_three_forms_in_an_aligned_binary_block(self):
        # A finite instance with an actual pair of primes among three forms.
        # The infinite theorem uses a larger admissible family.
        step = 60
        offsets = [0, step, 2*step]
        prime_powers = [(17, 5, -1), (53, 10, 1), (13, 1, 1), (277, 5, -1)]
        conditions = [(128, 1), (3, 1), (5, 1)]
        for ell, residue, sign in prime_powers:
            self.assertEqual([legendre(residue+i, ell) for i in offsets], [sign]*3)
            conditions.append((ell, residue))
        tags = [(k*step//2)**2 + 1 for k in (1, 2)]
        self.assertEqual(tags, [17*53, 13*277])
        self.assertEqual(gcd(*tags), 1)
        modulus = prod(m for m, _ in conditions)
        origin = sum(z*(modulus//m)*pow(modulus//m, -1, m) for m, z in conditions) % modulus
        self.assertEqual((modulus, origin), (6229441920, 3285959041))
        for m, z in conditions:
            self.assertEqual(origin % m, z)
        values = [2*modulus + origin + i for i in offsets]
        self.assertEqual([v % 128 for v in values], [1, 61, 121])
        self.assertTrue(all(gcd(v, modulus) == 1 for v in values))
        self.assertEqual({v.bit_length() for v in values}, {34})
        primes = [v for v in values if all(v % d for d in range(2, isqrt(v)+1))]
        self.assertEqual(primes, [15744842881, 15744842941])
        for prime in primes:
            self.assertEqual([legendre(m, prime) for m in tags], [-1, -1])
        p, q = primes
        self.assertEqual([legendre(p*p+4, q), legendre(q*q+4, p)], [-1, -1])
        n = p*q
        self.assertEqual(n, 247900078292066953021)
        midpoint = isqrt(n) + 1
        self.assertEqual((midpoint, midpoint**2-n), ((p+q)//2, 30**2))


if __name__ == "__main__":
    unittest.main()
