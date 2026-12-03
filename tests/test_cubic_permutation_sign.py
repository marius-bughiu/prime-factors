"""Direct cycles and independent finite-field checks of the cubic sign formula."""

from itertools import product
from math import gcd, lcm
import unittest

from tests.test_cubic_power_permutation import read


def literal_sign(modulus, exponent):
    size = modulus * modulus
    images = []
    for row in product(range(modulus), repeat=2):
        a, b = read(row, exponent, modulus)
        images.append(modulus * a + b)
    if len(set(images)) < size:
        return 0
    visited = set()
    cycles = 0
    for start in range(size):
        if start in visited:
            continue
        cycles += 1
        i = start
        while i not in visited:
            visited.add(i)
            i = images[i]
    return (-1) ** (size - cycles)


def small_jacobi(a, n):
    """Euler's criterion at each odd prime factor, retaining multiplicity."""
    answer = 1
    d = 3
    while n > 1:
        if n % d:
            d += 2
            continue
        value = pow(a % d, (d - 1) // 2, d)
        answer *= -1 if value == d - 1 else value
        n //= d
    return answer


def fixed_triples(p, envelope):
    def subgroup(m):
        return range(0, envelope, envelope // m)

    def triple(a, b):
        return tuple(sorted((a, b, (-a - b) % envelope)))

    result = {triple(a, b) for a, b in product(subgroup(p - 1), repeat=2)}
    for m in (p * p - 1, p * p + p + 1):
        for a in subgroup(m):
            result.add(triple(a, (p * a) % envelope))
    return sorted(result)


def derivative(a, b, p, field):
    """Differentiate the literal recurrence simultaneously in A and B."""
    x = (3, 0, 0)
    y = (a, 1, 0)
    z = ((a*a - 2*b) % field, (2*a) % field, -2 % field)
    for _ in range(p):
        new = [a*z[i] - b*y[i] + x[i] for i in range(3)]
        new[1] += z[0]
        new[2] -= y[0]
        x, y, z = y, z, tuple(v % field for v in new)
    return x


def determinant_mod(matrix, field):
    det = 1
    for i, row in enumerate(matrix):
        pivot = next(k for k in range(i, len(matrix)) if matrix[k][i])
        if i != pivot:
            matrix[i], matrix[pivot] = matrix[pivot], row
            det = -det
        row = matrix[i]
        det = det * row[i] % field
        inverse = pow(row[i], -1, field)
        for lower in matrix[i+1:]:
            scale = lower[i] * inverse % field
            for j in range(i, len(row)):
                lower[j] = (lower[j] - scale*row[j]) % field
    return det


class CubicPermutationSignTests(unittest.TestCase):
    def test_literal_signs_at_composite_and_prime_exponents(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            m = p*p + p + 1
            env = lcm(p*p - 1, m)
            disc = m * (1 - p*p if p % 4 == 3 else 1)
            for exponent in range(1, 50, 2):
                predicted = small_jacobi(disc, exponent) if gcd(env, exponent) == 1 else 0
                self.assertEqual(literal_sign(p, exponent), predicted, (p, exponent))

    def test_crt_and_equal_public_bytes(self):
        for p, q, left, right in ((5, 7, -1, 1), (5, 13, -1, -1),
                                  (23, 37, -1, 1), (29, 47, 1, 1)):
            self.assertEqual(literal_sign(p, q), left)
            self.assertEqual(literal_sign(q, p), right)
            if p == 5:
                self.assertEqual(literal_sign(p*q, p*q), left*right)
        self.assertEqual(23*37 % 256, 83)
        self.assertEqual(29*47 % 256, 83)

    def test_divided_difference_discriminants(self):
        # The auxiliary prime field contains all envelope-th roots of unity.
        for p, field, generator in ((3, 313, 7), (5, 1489, 2), (7, 4561, 51)):
            a, b, c = 1 - p, 1 - p*p, p*p + p + 1
            env = lcm(-b, c)
            self.assertEqual(len({pow(generator, i, field) for i in range(env)}), env)
            triples = fixed_triples(p, env)
            self.assertEqual(len(triples), p*p)
            matrix = []
            total = 1
            for triple in triples:
                s = sum(pow(generator, i, field) for i in triple) % field
                t = sum(pow(generator, -i, field) for i in triple) % field
                val1, ds, dt = derivative(s, t, p, field)
                val2, dt2, ds2 = derivative(t, s, p, field)
                self.assertEqual((val1, val2), (s, t))
                jac = ((ds - 1)*(dt2 - 1) - dt*ds2) % field
                fixed = sum((p*i) % env == i for i in triple)
                if len(set(triple)) == 1:
                    expected = b*(1 - p**3)
                elif len(set(triple)) == 2:
                    expected = a*b
                else:
                    expected = {0: c, 1: b, 3: a*a}[fixed]
                self.assertEqual(jac, expected % field)
                total = total * jac % field
                matrix.append([pow(s, i, field)*pow(t, j, field) % field
                               for i, j in product(range(p), repeat=2)])
            self.assertEqual(pow(determinant_mod(matrix, field), 2, field), total)
