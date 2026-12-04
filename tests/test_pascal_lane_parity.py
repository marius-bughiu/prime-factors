"""Direct Pascal-entry parities in adjacent residue classes."""
from math import comb, gcd
import unittest


def actual_hits(n):
    return [int(gcd(comb(n-1, k), n) > 1) for k in range(n)]


def folded(hits, modulus):
    counts = [0] * modulus
    for k, value in enumerate(hits):
        counts[k % modulus] += value
    return counts


def lift_square(n, width):
    ending = 1
    readings = []
    for bits in range(4, width + 1):
        modulus = 1 << bits
        total = visits = 0
        for lane in (ending-1, ending):
            for k in range(lane, n, modulus):
                visits += 1
                total += gcd(comb(n-1, k), n) > 1
        readings.append((modulus, ending, total % 2, visits))
        if total % 2 == 0:
            ending += modulus // 2
    return ending, readings


class PascalLaneParityTests(unittest.TestCase):
    def test_derivative_at_every_lane_odd_and_even_moduli(self):
        for p, q in ((3, 5), (5, 7), (7, 11), (11, 13), (11, 19), (17, 29)):
            n = p*q
            hits = actual_hits(n)
            for m in range(1, 39):
                counts = folded(hits, m)
                for r in range(m):
                    self.assertEqual(counts[(r-1) % m] - counts[r],
                                     int(p*p % m == r) - int((n-p*p) % m == r))
                    if m % 2 == 0 and r % 2:
                        self.assertEqual((counts[r-1] + counts[r]) % 2, int(p*p % m == r))

    def test_the_complementary_endpoint_has_even_parity(self):
        n = 11 * 19
        counts = folded(actual_hits(n), 16)
        self.assertEqual((counts[8] + counts[9]) % 2, 1)
        self.assertEqual(121 % 16, 9)
        self.assertEqual((counts[7] + counts[8]) % 2, 1)
        self.assertEqual((n-121) % 16, 8)
        self.assertNotEqual(121 % 16, 8)

    def test_product_only_replay_at_seven_bits(self):
        n = 8137
        root, readings = lift_square(n, 7)
        self.assertEqual(readings, [(16, 1, 1, 1018), (32, 1, 1, 510),
                                    (64, 1, 0, 256), (128, 33, 0, 128)])
        self.assertEqual(root, 97)
        choices = [u for u in range(64, 128) if u*u % 128 == root]
        self.assertEqual(choices, [79, 113])
        self.assertEqual([u for u in choices if n % u == 0], [79])
        self.assertEqual(n // 79, 103)
        self.assertEqual(sum(r[3] for r in readings), 1912)


if __name__ == "__main__":
    unittest.main()
