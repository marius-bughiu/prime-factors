"""Small integer-coordinate and local controls for the discriminant -15 model."""

from math import comb, gcd, isqrt
import unittest

from test_cubic_hasse_cm_coverage import CM_J, character, model, smooth


# In the integral basis 1,j the class equation gives j²=121287375−191025j.
def mul(z, w, m):
    a, b = z
    c, d = w
    return ((a*c + 121287375*b*d) % m,
            (a*d + b*c - 191025*b*d) % m)


def add(z, w, m):
    return ((z[0] + w[0]) % m, (z[1] + w[1]) % m)


def power(z, n, m):
    value = (1, 0)
    while n:
        if n % 2:
            value = mul(value, z, m)
        z = mul(z, z, m)
        n //= 2
    return value


def curve(m):
    j, delta = (0, 1), (1728, -1)
    t = mul(j, delta, m)
    return mul((3, 0), t, m), mul((2, 0), mul(t, delta, m), m)


def norm(z, m):
    a, b = z
    return (a*a - 191025*a*b - 121287375*b*b) % m


def local_hasse(p):
    # The unshifted trinomial has terms indexed by i copies of X³,
    # 2h−3i copies of AX and 2i−h copies of B.
    h = (p-1)//2
    a, b = curve(p)
    value = (0, 0)
    for i in range((h+1)//2, 2*h//3+1):
        k = 2*h - 3*i
        coefficient = comb(h, i)*comb(h-i, k) % p
        term = mul(power(a, k, p), power(b, h-i-k, p), p)
        value = add(value, mul((coefficient, 0), term, p), p)
    return value


def translated_values(n):
    # Direct polynomial multiplication over the pair ring, followed by the
    # binomial translation. This bounded control takes only N as input.
    a, b = curve(n)
    h = (n-1)//2
    coefficients = [(1, 0)]
    for _ in range(h):
        result = [(0, 0)] * (len(coefficients)+3)
        for i, current in enumerate(coefficients):
            result[i] = add(result[i], mul(b, current, n), n)
            result[i+1] = add(result[i+1], mul(a, current, n), n)
            result[i+3] = add(result[i+3], current, n)
        coefficients = result
    shifts = [mul((comb(2*h+i, i) % n, 0), c, n)
              for i, c in enumerate(coefficients[2*h:])]
    last = (isqrt(48*n+1) - 5)//12
    readings = []
    for site in range(last+1):
        value = (0, 0)
        for coefficient in reversed(shifts):
            value = add(mul((site, 0), value, n), coefficient, n)
        readings.append(value)
    return readings


class QuadraticCMTests(unittest.TestCase):
    def test_integer_coordinate_grid(self):
        n = 23*29
        readings = translated_values(n)
        self.assertEqual(len(readings), 15)
        self.assertEqual(readings[:3], [(638, 203), (319, 580), (609, 174)])
        self.assertEqual(gcd(n, *(v for row in readings for v in row)), 29)
        self.assertTrue(any(row != (0, 0) for row in readings))

    def test_first_nine_miss_but_quadratic_model_separates(self):
        p, q = 463, 631
        for d, j in CM_J.items():
            a, b = model(j)
            self.assertTrue(smooth(a, b, p) and smooth(a, b, q))
            self.assertEqual(character(d, p)*character(d, q), 1)
        self.assertEqual((character(-15, p), character(-15, q)), (-1, 1))
        disc = 191025**2 + 4*121287375
        self.assertEqual((character(disc, p), character(disc, q)), (-1, 1))
        for prime in (p, q):
            a, b = curve(prime)
            discriminant_factor = add(mul((4, 0), power(a, 3, prime), prime),
                                      mul((27, 0), power(b, 2, prime), prime), prime)
            self.assertNotEqual(norm(discriminant_factor, prime), 0)
        self.assertEqual(local_hasse(p), (0, 0))
        self.assertEqual(local_hasse(q), (599, 0))
        self.assertNotEqual(norm(local_hasse(q), q), 0)

    def test_exceptional_prime_support(self):
        self.assertEqual(191025**2 + 4*121287375, 3**6 * 5**3 * 7**4 * 13**2)
        self.assertEqual(121287375, 3**6 * 5**3 * 11**3)
        self.assertEqual(1728**2 + 191025*1728 - 121287375, 3**6 * 7**4 * 11**2)

    def test_failed_base_prime_when_roots_coincide(self):
        p = 13
        roots = [r for r in range(p) if (r*r+191025*r-121287375) % p == 0]
        self.assertEqual(len(roots), 1)
        # j−r vanishes at the sole geometric root. Its j-coordinate is 1.
        self.assertEqual(norm((-roots[0], 1), p), 0)
        self.assertEqual(gcd(p, -roots[0], 1), 1)


if __name__ == "__main__":
    unittest.main()
