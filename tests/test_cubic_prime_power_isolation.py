"""Finite class-one prime-sum controls, represented as rational coefficients of log primes."""

from fractions import Fraction
from math import gcd, isqrt
import unittest


def prime_power(n):
    if n < 2:
        return None
    for base in range(2, isqrt(n) + 1):
        if n % base == 0:
            rest = n
            exponent = 0
            while rest % base == 0:
                rest //= base
                exponent += 1
            return (base, exponent) if rest == 1 else None
    return n, 1


def legendre(n, prime):
    residue = pow(n, (prime - 1) // 2, prime)
    return -1 if residue == prime - 1 else residue


def raw_log_coefficients(modulus, aux, cutoff):
    result = {}
    for point in range(1, cutoff + 1, modulus):
        power = prime_power(point)
        if power is None:
            continue
        base, _ = power
        coefficient = (1 - legendre(point, aux)) * (
            Fraction(1, point) - Fraction(1, cutoff)
        )
        if coefficient:
            result[base] = result.get(base, 0) + coefficient
    return result


class CubicPrimePowerIsolation(unittest.TestCase):
    def test_exact_finite_sum(self):
        n = 2257
        aux = 383
        self.assertEqual(prime_power(aux), (aux, 1))
        self.assertEqual((aux % 8, gcd(n, aux)), (7, 1))
        cube = 47**3
        previous = [
            (v, prime_power(v), legendre(v, aux))
            for v in range(1, cube, n) if prime_power(v) is not None
        ]
        self.assertEqual(previous, [(v, (v, 1), 1) for v in (9029, 22571, 40627, 63197, 90281)])
        self.assertEqual((cube, (cube - 1) // n, prime_power(cube), legendre(cube, aux)),
                         (103823, 46, (47, 3), -1))
        self.assertEqual(raw_log_coefficients(n, aux, cube), {})
        self.assertEqual(raw_log_coefficients(n, aux, cube + 1), {47: Fraction(1, 5389659576)})
        lifted = 18480 * n
        self.assertEqual((lifted, lifted % 4, 47 % 4), (41709360, 0, 3))
        self.assertNotEqual(cube % lifted, 1)

    def test_single_and_paired_signed_powers(self):
        p, q = 37, 61
        n = p * q
        a, b = 47, 30181
        self.assertEqual(prime_power(b), (b, 1))
        for base in (a, b):
            self.assertEqual(legendre(base**3, 383), -1)
            for prime in (p, q):
                self.assertNotEqual(base % prime, 1)
                self.assertEqual(pow(base, 3, prime), 1)
            # One complete period, including exponent zero.
            tests = [
                (gcd(pow(base, j, n) - 1, n), gcd(pow(base, j, n) + 1, n))
                for j in range(3)
            ]
            self.assertEqual(tests, [(n, 1), (1, 1), (1, 1)])
        self.assertEqual((a % p, a % q, b % p, b % q), (10, 47, 26, 47))
        self.assertEqual((gcd(b - a, n), gcd(b - a*a, n)), (61, 37))
        self.assertEqual((b**3, (b**3 - 1) // n), (27491654419741, 12180617820))

    def test_fresh_equal_order_control(self):
        p, q, base, aux = 307, 433, 631, 23
        n = p * q
        for prime in (p, q, base, aux):
            self.assertEqual(prime_power(prime), (prime, 1))
        self.assertEqual((n, n.bit_length(), p.bit_length(), q.bit_length()), (132931, 18, 9, 9))
        self.assertEqual((aux % 8, gcd(aux, n), legendre(base**3, aux)), (7, 1, -1))
        self.assertEqual(base**3, 1 + 1890 * n)
        self.assertEqual([pow(base, j, n) for j in range(4)], [1, 631, 132299, 1])
        self.assertEqual([(gcd(pow(base, j, n) - 1, n), gcd(pow(base, j, n) + 1, n))
                          for j in range(3)], [(n, 1), (1, 1), (1, 1)])
        first, last = isqrt(n) + 1, (p + q) // 2
        square_hits = [m for m in range(first, last + 1) if isqrt(m*m - n)**2 == m*m - n]
        self.assertEqual((first, square_hits, last - first + 1), (365, [370], 6))
