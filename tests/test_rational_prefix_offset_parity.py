import math
import unittest

from experiments.regulator_trace_controls import jacobi


class RationalPrefixOffsetParityTests(unittest.TestCase):
    def test_inclusive_left_and_right_endpoints(self):
        for p, q in [(73, 89), (197, 229)]:
            product = p * q
            prefix = [0]
            for x in range(1, product):
                prefix.append((prefix[-1] + jacobi(x, product)) % 2)
            for denominator in (3, 5, 16, 64):
                radius = p // denominator
                for numerator in range(1, denominator):
                    center = numerator * product // denominator
                    for shift in range(-radius, radius + 1):
                        self.assertEqual(prefix[center + shift], (prefix[center] + shift) % 2)

    def test_exact_least_prime_gap_can_change_the_answer(self):
        product = 73 * 89
        center = 23 * product // 64
        self.assertEqual(center, 2334)
        self.assertEqual(64 * (center + 2) - 23 * product, 73)
        self.assertEqual(math.gcd(center + 2, product), 73)
        self.assertEqual((jacobi(center + 1, product) + jacobi(center + 2, product)) % 2, 1)
