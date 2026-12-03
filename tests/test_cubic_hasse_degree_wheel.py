"""Small prime products realizing different orders at a common product residue."""

from math import comb, gcd, isqrt
import unittest


def primes_in_band(low, high, residue):
    return [n for n in range(low + 1, high + 1) if n % 6 == residue
            and all(n % d for d in range(2, isqrt(n) + 1))]


def partner_degree(p, q):
    """Expand the partner polynomial of X^3+1, searching from its high end."""
    h = (p - 1) // 2
    for j in range(h, -1, -1):
        exponent = j + 2*h
        if exponent % 3 == 0 and comb(exponent, j)*comb(h, exponent//3) % q:
            return j
    raise AssertionError("zero partner polynomial")


class CubicDegreeWheelTests(unittest.TestCase):
    def test_common_remainder_has_three_distinct_orders(self):
        for p, q, order in [(887, 673, 443), (827, 733, 413), (881, 751, 440)]:
            self.assertEqual(p*q % 9240, 5591)
            self.assertEqual(partner_degree(p, q), order)

    def test_wheel_has_960_encoded_units(self):
        words = [d for d in range(4620) if gcd(2*d+1, 9240) == 1 and (2*d+1) % 6 == 5]
        self.assertEqual(len(words), 960)
        for r in (17, 5591, 9239):
            for d in words:
                q = r * pow(2*d+1, -1, 9240) % 9240
                self.assertEqual(q % 6, 1)
                self.assertEqual(q*(2*d+1) % 9240, r)

    def test_all_three_order_bits_at_each_odd_four_bit_product(self):
        observed = {r: set() for r in range(1, 16, 2)}
        width = 163
        for p in primes_in_band(7*width, 8*width, 5):
            for q in primes_in_band(6*width, 7*width, 1):
                observed[p*q % 16].add(partner_degree(p, q) % 8)
        self.assertTrue(all(words == set(range(8)) for words in observed.values()))


if __name__ == "__main__":
    unittest.main()
