from itertools import combinations
from math import isqrt
import unittest

from experiments.three_dyadic_prefix_menus import direct_control
from experiments.three_dyadic_signed_byte import COMPOSED, EIGHT, controls, select, signed_byte


class ThreeDyadicSignedByteTest(unittest.TestCase):
    def test_each_dyadic_addition_has_a_prime_witness(self):
        matched = controls()
        self.assertEqual([r['numerator'] for r in matched], [3, 6, 30, 35])
        for entry in matched:
            a, b = entry['products']
            self.assertEqual(a['panel'], b['panel'])
            self.assertNotEqual(a['sum_byte'], b['sum_byte'])

    def test_both_menus_on_small_prime_products(self):
        primes = [p for p in range(5, 100) if all(p % d for d in range(2, isqrt(p)+1))]
        seen = {}
        for p, q in combinations(primes, 2):
            if p*q % 8 != 1:
                continue
            raw = direct_control(p, q, 384, 35)['raw_word']
            for menu in (COMPOSED, EIGHT):
                key = (menu, p*q % 768, raw & select(menu))
                self.assertEqual(seen.setdefault(key, signed_byte(p, q)), signed_byte(p, q))

    def test_extra_public_product_bit(self):
        # Shifting one factor by 384 keeps every proper width-384 parity.
        first = direct_control(5, 13, 384, 383)
        second = direct_control(13, 389, 384, 383)
        self.assertEqual(first['raw_word'], second['raw_word'])
        self.assertEqual(5*13 % 384, 13*389 % 384)
        self.assertNotEqual(5*13 % 768, 13*389 % 768)
        self.assertEqual((signed_byte(5, 13), signed_byte(13, 389)), (18, 146))


if __name__ == '__main__':
    unittest.main()
