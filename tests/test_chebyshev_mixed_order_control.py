"""Reconstruct the projected logarithms and the positive certificate rows."""
from math import gcd
import unittest


def binary_log(base, target, modulus, bits):
    value = 0
    for bit in range(bits):
        residual = target * pow(base, -value, modulus) % modulus
        sign = pow(residual, 1 << (bits-bit-1), modulus)
        if sign == modulus-1:
            value += 1 << bit
        elif sign != 1:
            raise ValueError("outside the cyclic projection")
    if pow(base, value, modulus) != target:
        raise ValueError("inconsistent discrete logarithm")
    return value


def positive_projection(left, right, modulus):
    # At least one log is odd after the joint power of two is removed.
    anchor, other = (left,right) if left % 2 else (right,left)
    inverse = pow(anchor, -1, modulus)
    remainder, next_remainder = modulus, other*inverse % modulus
    coefficient, next_coefficient = 0, 1
    choices = []
    while next_remainder:
        if next_coefficient > 0:
            choices.append((max(next_coefficient, next_remainder), next_coefficient))
        quotient, replacement = divmod(remainder, next_remainder)
        remainder, next_remainder = next_remainder, replacement
        coefficient, next_coefficient = next_coefficient, coefficient-quotient*next_coefficient
    _, best = min(choices)
    return best*inverse % modulus


class ChebyshevMixedOrderControl(unittest.TestCase):
    def test_projected_powers_and_bounds(self):
        for k, expected, bound in (
            (21, (20128651066107978437, 281081942863615768), 4226343407257624817),
            (111, (10538038464478190100, 2798193265593022052), 8072716000894483259),
        ):
            with self.subTest(k=k):
                p = k * 2**128 + 1
                base = pow(5,k,p)
                a,b = (binary_log(base, pow(x,k,p), p, 128) for x in (2,3))
                common = gcd(gcd(a,b), 2**127)
                self.assertEqual(common, 2)
                m = 2**127//common
                t = positive_projection(a//common, b//common, m)
                row = ((a//common)*t%m, (b//common)*t%m)
                self.assertEqual(row, expected)
                generator = pow(5, 4*k, p)
                self.assertEqual(pow(generator, 2**125, p), p-1)
                for x, coordinate in zip((2,3),row):
                    self.assertEqual(pow(x,2*k*t,p), pow(generator,coordinate,p))
                self.assertEqual((m-1)//max(row), bound)
                self.assertGreater(bound, 10**12)
                divisor = gcd(*row)
                u,v = (coordinate//divisor for coordinate in row)
                self.assertEqual(gcd(u,v),1)
                self.assertGreater(u,10**12)
                self.assertLess(max(row)*10**12,m)
                residues = set()
                for twos in range(25):
                    for threes in range(25-twos):
                        value = pow(2,twos,p)*pow(3,threes,p)%p
                        key = min(value, p-value)
                        self.assertNotIn(key,residues)
                        residues.add(key)
                self.assertEqual(len(residues),325)
