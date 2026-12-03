"""Small integer controls for the factorial-scaled trinomial observations."""
from math import comb, factorial, gcd, lcm
import unittest


def central(n):
    return sum(comb(n, 2 * j) * comb(2 * j, j) * 3 ** (n - j)
               for j in range(n // 2 + 1))


class TrinomialPrecision(unittest.TestCase):
    def test_integer_scaled_recurrence(self):
        older, newer = 1, 3
        for k in range(25):
            older, newer = newer, 3 * (2 * k + 3) * newer + 3 * (k + 1) ** 2 * older
            self.assertEqual(newer, factorial(k + 2) * central(k + 2))

    def test_all_compatible_digits(self):
        p, q, n, h = 5, 7, 35, 17
        scale, target = factorial(h), central(h)
        self.assertEqual(target % n, 25)
        for e, count in enumerate([35, 35, 35, 5, 1, 1]):
            modulus = n ** e
            # One complete period of the actual scaled reading and target digit.
            period = lcm(n, modulus // gcd(scale, modulus))
            observed = scale * target % modulus
            possible = {k % n for k in range(period) if scale * k % modulus == observed}
            self.assertEqual(len(possible), count)
            if e == 3:
                self.assertEqual(possible, {k for k in range(n) if k % q == target % q})
            if e >= 4:
                self.assertEqual(possible, {target % n})

    def test_higher_digits_require_actual_integer_lifts(self):
        n, h, exponent = 91, 45, 5
        scale, target = factorial(h), central(h)
        modulus = n**exponent
        observed = scale * target % modulus
        period = lcm(n, modulus // gcd(scale, modulus))
        matches = [k for k in range(period) if scale * k % modulus == observed]
        self.assertEqual((target % n, target % 169), (32, 136))
        self.assertEqual([k for k in matches if k < n], [])
        self.assertEqual(sorted({k % n for k in matches}), [6, 19, 32, 45, 58, 71, 84])

    def test_public_fixture_has_a_zero_prime_digit(self):
        residue = central((5063 - 1) // 2) % 5063
        self.assertEqual((residue, gcd(residue, 5063)), (3735, 83))

    def test_block_with_fresh_boundary_values(self):
        n, h = 35, 17
        self.assertEqual(lcm(*range(1, 10)), lcm(*range(1, 11)))
        self.assertNotEqual(3 * (2 * 10 - 1) % 10, 0)
        for a, expected_scale, common in [(13, 4080, 5), (15, 17, 1)]:
            # At the first step both input scales are 1.
            left, right, older_scale, scale = central(a), central(a + 1), 1, 1
            for j in range(a + 2, h + 1):
                left, right = right, 3 * (2 * j - 1) * right + 3 * (j - 1) * (scale // older_scale) * left
                older_scale, scale = scale, j * scale
            self.assertEqual((scale, gcd(scale, n)), (expected_scale, common))
            self.assertEqual(right, scale * central(h))

    def test_factorial_and_scaled_observations_can_first_differ(self):
        p, q, n, h = 7, 11, 77, 38
        scale, target = factorial(h), central(h)
        self.assertEqual(target % n, 66)
        self.assertEqual([next(e for e in range(1, 8) if x % n**e)
                          for x in (scale, scale * target)], [4, 5])


if __name__ == "__main__":
    unittest.main()
