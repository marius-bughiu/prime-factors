import unittest

from experiments.mixed_ratio_heights import jacobi


class DyadicPrefixCeilingTests(unittest.TestCase):
    def test_signed_readings_agree_through_the_seventh_cutoff(self):
        for p, q, expected_sum in ((257, 281, 26), (73, 337, 154)):
            n = p * q
            self.assertEqual(n % 256, 25)
            self.assertEqual((p + q) % 256, expected_sum)
            self.assertEqual((p + q) % 8, 2)
            stops = {n // 2**j for j in range(1, 8)}
            total = 0
            for i in range(1, max(stops) + 1):
                total += jacobi(i, n)
                if i in stops:
                    self.assertEqual(total % 2, 0, (n, i))

    def test_lift_preserves_xor_and_signed_sum(self):
        t = 0
        for k in range(33):
            step = 2**k
            modulus = 256 * step
            a, b = 73 + 128*t, 81 + 128*t
            self.assertEqual(a*b % modulus, 25)
            self.assertEqual(a ^ b, 24)
            self.assertEqual((a+b) % 256, 154)
            if (a*b - 25) // modulus % 2:
                t += step
