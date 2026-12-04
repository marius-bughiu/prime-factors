"""Numerical controls for the class-one sum at the padded progression modulus."""

from math import gcd, isqrt
import unittest

from tests.test_cubic_prime_power_isolation import legendre, prime_power


BASE = 164675281


class LiftedCubicPrimePowerIsolation(unittest.TestCase):
    def test_padded_base(self):
        self.assertEqual(prime_power(BASE), (BASE, 1))
        self.assertEqual(divmod(BASE, 18480), (8911, 1))
        self.assertEqual(BASE % 2257, 47)
        self.assertEqual(legendre(23, BASE), -1)

    def test_two_prescribed_auxiliaries(self):
        examples = (
            (37, 61, 2257, 41709360, 729913799, 17, 107066033509940589, 8),
            (1399, 2083, 2914117, 53852882160, 80779323239, 1, 82923244890969, 34),
        )
        for p, q, n, modulus, aux, shift, cube_index, earlier_index in examples:
            with self.subTest(n=n):
                self.assertEqual((p*q, 18480*n), (n, modulus))
                for prime in (p, q, aux):
                    self.assertEqual(prime_power(prime), (prime, 1))
                self.assertEqual(divmod(aux, modulus), (shift, modulus//2 - 1))
                self.assertEqual((aux % 8, gcd(aux, modulus)), (7, 1))
                self.assertEqual(legendre(BASE, aux), -1)
                self.assertEqual(legendre(BASE**3, aux), -1)
                self.assertEqual(BASE**3, 1 + cube_index*modulus)
                for prime in (p, q):
                    self.assertNotEqual(BASE % prime, 1)
                    self.assertEqual(pow(BASE, 3, prime), 1)
                gcds = [(gcd(pow(BASE, j, n)-1, n), gcd(pow(BASE, j, n)+1, n))
                        for j in range(3)]
                self.assertEqual(gcds, [(n, 1), (1, 1), (1, 1)])

                # Each concrete auxiliary also allows a different base before the cube.
                earlier = 1 + earlier_index*modulus
                self.assertLess(earlier, BASE**3)
                self.assertEqual(prime_power(earlier), (earlier, 1))
                self.assertEqual(legendre(earlier, aux), -1)

    def test_fresh_fermat_comparison(self):
        n = 2914117
        start = isqrt(n - 1) + 1
        self.assertEqual(start, 1708)
        for a in range(start, 1741):
            delta = a*a - n
            self.assertNotEqual(isqrt(delta)**2, delta)
        b = isqrt(1741**2 - n)
        self.assertEqual((1741-b, 1741+b, 1741-start+1), (1399, 2083, 34))
        self.assertEqual(b*b, 1741**2-n)
