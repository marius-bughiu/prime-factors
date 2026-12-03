"""Independent companion-matrix replay of the bounded variable Lucas readings."""

from itertools import combinations
from math import gcd, isqrt
import unittest


def jacobi(a, n):
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def multiply(x, y, modulus):
    a, b, c, d = x
    e, f, g, h = y
    return tuple(v % modulus for v in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def lucas(P, Q, exponent, n):
    matrix = (P, -Q, 1, 0)
    power = (1, 0, 0, 1)
    for bit in bin(exponent)[2:]:
        power = multiply(power, power, n)
        if bit == '1':
            power = multiply(power, matrix, n)
    return power[2]


def width_band(n, bits, sign):
    upper = 2**bits - 1
    if sign == 1:
        lower_sum = isqrt(4*n) + 1  # the selected products are nonsquares
        upper_sum = upper + n // upper
        return [s for s in range(lower_sum, upper_sum+1) if s % 4 == (n+1) % 4]
    lower_prime = (n+upper-1) // upper
    return [g for g in range(1, upper-lower_prime+1) if g % 4 == (n-1) % 4]


def midpoints_until_square(n):
    # Odd factors require h=(p+q)/2 to be odd for N=1 mod 4, even otherwise.
    start = isqrt(n) + 1
    start += (start - (n % 4 == 1)) % 2
    for trials, midpoint in enumerate(range(start, (n+1)//2+1, 2), 1):
        t = isqrt(midpoint*midpoint - n)
        if t*t == midpoint*midpoint - n:
            return trials, (midpoint-t, midpoint+t)


class VariableLucasReadout(unittest.TestCase):
    def test_selected_sum_and_gap(self):
        for p, q, P, Q, r, k, fixed, failed, band_count, dyadic_count, trials in (
            (2593, 3889, 2, -1, 3, 4, 5279340, 3761229, 51, 6, 33),
            (149, 251, 1, -3, 5, 2, 31043, 15741, 27, 4, 4),
        ):
            n = p*q
            bits = p.bit_length()
            self.assertEqual((q.bit_length(), n.bit_length()), (bits, 2*bits))
            self.assertTrue(all(v % i for v in (p, q) for i in range(2, isqrt(v)+1)))
            discriminant = P*P - 4*Q
            self.assertEqual(gcd(n, Q*discriminant), 1)
            sign = jacobi(discriminant, n)
            e = n - sign
            self.assertEqual((e % r**k, e % r**(k+1) == 0), (0, False))
            self.assertEqual(lucas(P, Q, e, n), 0)
            self.assertEqual(lucas(P, Q, e//r, n), failed)
            self.assertEqual(lucas(3, 1, n-jacobi(5, n), n), fixed)
            self.assertEqual((gcd(failed, n), gcd(fixed, n)), (1, 1))
            band = width_band(n, bits, sign)
            self.assertEqual(len(band), band_count)
            squares = {i*i % 256 for i in range(256)}
            stronger = [v for v in band if ((v//2)**2-sign*n) % 256 in squares]
            self.assertEqual(len(stronger), dyadic_count)
            modulus = r**(2*k)
            tags = {(n+sign) % modulus, -(n+sign) % modulus}
            for candidates in (band, stronger):
                self.assertEqual([v for v in candidates if v % modulus in tags],
                                 [p+q if sign == 1 else q-p])
            self.assertEqual(midpoints_until_square(n), (trials, (p, q)))

    def test_local_recurrence_and_every_observed_power_on_small_products(self):
        primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
        observations = set()
        for p, q in combinations(primes, 2):
            n = p*q
            for P, Q in ((2, -1), (1, -3), (3, 1), (-1, 2), (1, 1)):
                D = P*P-4*Q
                if gcd(Q*D, n) != 1:
                    continue
                sign = jacobi(D, n)
                self.assertEqual(sign, jacobi(D, p)*jacobi(D, q))
                e = n - sign
                u, v = 0, 1
                for _ in range(e):
                    u, v = v, (P*v-Q*u) % n
                self.assertEqual(lucas(P, Q, e, n), u)
                if u:
                    continue
                for r in (2, 3, 5, 7):
                    if e % r or not lucas(P, Q, e//r, n):
                        continue
                    h = r
                    while e % (r*h) == 0:
                        h *= r
                    modulus = h*h
                    v = p+q if sign == 1 else q-p
                    self.assertIn(v % modulus, {(n+sign) % modulus, -(n+sign) % modulus})
                    observations.add(sign)
        self.assertEqual(observations, {-1, 1})


if __name__ == '__main__':
    unittest.main()
