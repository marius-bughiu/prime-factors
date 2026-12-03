"""Check the unit-twist count on two small mixed prime pairs."""

import math
import unittest


def central_at_one(index, constant):
    half = (index - 1) // 2
    degree = 2 * half
    return sum(
        math.comb(half, j) * math.comb(3*j, degree) * constant**(half-j)
        for j in range((degree + 2) // 3, half + 1)
    )


class CubicHasseUnitTwistTests(unittest.TestCase):
    def test_exact_support_at_the_carry(self):
        for ordinary in (7, 13, 19, 31, 37, 43):
            for inert in (5, 11, 17, 23, 29, 41, 47, 53, 59, 71):
                if inert >= 2*ordinary:
                    continue
                a = (inert - 5) // 6
                half = (inert - 1) // 2
                active = []
                for k in range(a + 1):
                    j = 2*a + 2 + k
                    value = math.comb(half, j) * math.comb(3*j, 2*half)
                    if value % ordinary:
                        active.append(k)
                degree = min(a, (ordinary - 3 - (inert - 1) % ordinary) // 3)
                self.assertEqual(active, list(range(degree + 1)), (inert, ordinary))

    def test_every_unit_at_3953(self):
        n, ordinary, inert = 3953, 67, 59
        half = (n-1)//2
        terms = [(half-j, math.comb(half, j)*math.comb(3*j, 2*half) % n)
                 for j in range((2*half+2)//3, half+1)]
        self.assertEqual(sum(c for _, c in terms) % n, 3717)
        for modulus in (inert, ordinary):
            for b in range(1, modulus):
                value = sum(c*pow(b, i, modulus) for i, c in terms)
                self.assertEqual(value % modulus == 0, modulus == inert)

    def test_exact_unit_fibers_in_both_prime_orders(self):
        for inert, ordinary, exceptional in ((11, 19, 8), (23, 19, 6)):
            product = inert * ordinary
            self.assertEqual(
                [b for b in range(1, ordinary) if central_at_one(inert, b) % ordinary == 0],
                [exceptional],
            )
            failures = []
            for b in range(1, product):
                if math.gcd(product, b) == 1:
                    observed = central_at_one(product, b)
                    divisor = math.gcd(product, observed)
                    expected = product if b % ordinary == exceptional else inert
                    self.assertEqual(divisor, expected)
                    if divisor == product:
                        failures.append(b)
            self.assertEqual(len(failures), inert - 1)
            self.assertEqual(set(b % ordinary for b in failures), {exceptional})


if __name__ == "__main__":
    unittest.main()
