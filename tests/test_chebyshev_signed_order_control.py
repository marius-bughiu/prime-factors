"""Independent integer checks of both synthetic signed-order certificates."""
import unittest


class ChebyshevSignedOrderControl(unittest.TestCase):
    def test_half_order_witnesses(self):
        for k, expected, bits in (
            (21, 7145929705339707732730866756067132440577, 133),
            (111, 37771342728224169444434581424926271471617, 135),
        ):
            with self.subTest(k=k):
                modulus = k * 2**128 + 1
                self.assertEqual(modulus, expected)
                self.assertEqual(modulus.bit_length(), bits)
                self.assertEqual(k % 2, 1)
                self.assertLess(k, 2**128)
                self.assertEqual(pow(5, (modulus-1)//2, modulus), modulus-1)
                self.assertEqual(pow(2, k*2**126, modulus), modulus-1)
                self.assertEqual(pow(2, k*2**127, modulus), 1)
        self.assertGreater(2**126, 10**12)
