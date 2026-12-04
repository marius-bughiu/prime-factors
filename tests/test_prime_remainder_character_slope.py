"""Finite progression sums for the synthetic product 137 × 211."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt
import unittest


def prime_base(n):
    if n < 2:
        return None
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return p if n == 1 else None
    return n


def legendre(n, p):
    value = pow(n % p, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def coefficients(n, residue, endpoint, character):
    """Coefficients of log(prime) as exact fractions at a public endpoint."""
    out = {}
    for value in range(residue or n, endpoint + 1, n):
        base = prime_base(value)
        if base is None:
            continue
        weight = (1 - legendre(value, 7)) * character(value)
        coefficient = (Fraction(1, value) - Fraction(1, endpoint)) * weight
        if coefficient:
            out[base] = out.get(base, 0) + coefficient
    return {p: c for p, c in out.items() if c}


def log_value(terms):
    return sum((Decimal(p).ln() * Decimal(c.numerator) / Decimal(c.denominator)
                for p, c in terms.items()), Decimal(0))


class PrimeRemainderCharacterSlope(unittest.TestCase):
    def test_progression_twists_and_curvature(self):
        p, q = 137, 211
        n = p * q
        jacobi = lambda v: legendre(v, p) * legendre(v, q)
        for a in (1, 2, 5, p):
            raw = coefficients(n, a, 80*n, lambda _: 1)
            twisted = coefficients(n, a, 80*n, jacobi)
            self.assertEqual(twisted, {r: jacobi(a)*c for r, c in raw.items() if jacobi(a)})
        first = 50*n + 1
        self.assertEqual(prime_base(first), 1445351)
        self.assertEqual(coefficients(n, 1, first, jacobi), {})
        self.assertEqual(coefficients(n, 1, first+1, jacobi),
                         {first: 2*(Fraction(1, first)-Fraction(1, first+1))})
        with localcontext() as ctx:
            ctx.prec = 70
            phi = sum(gcd(a, n) == 1 for a in range(1, n+1))
            self.assertEqual(phi, 28560)
            ts = [20*n, 40*n, 80*n]
            raw = [log_value(coefficients(n, 1, t, jacobi)) for t in ts]
            centered = [v-Decimal(t).ln()/phi-17 for t, v in zip(ts, raw)]
            curvature = lambda v: v[2]-2*v[1]+v[0]
            self.assertGreater(curvature(raw), 0)
            self.assertLess(abs(curvature(raw)-curvature(centered)), Decimal('1e-66'))
            recovered = Decimal(4).ln() / (raw[2]-raw[0]-(centered[2]-centered[0]))
            self.assertLess(abs(recovered-phi), Decimal('1e-58'))

    def test_sharp_error_and_prime_count_horizon(self):
        # Normalize log-endpoint position to [0,2] in units of log(2).
        u, v = 28552, 28560
        a, b = Fraction(1, u), Fraction(1, v)
        epsilon = (a-b)/2
        for x in (Fraction(i, 10) for i in range(21)):
            y1, y2 = a*x, b*x+(a-b)
            report = (y1+y2)/2
            self.assertLessEqual(max(abs(y1-report), abs(y2-report)), epsilon)
        # Intervals for the free intercept at the two endpoints meet in one point.
        self.assertEqual(2*epsilon, 2*(a-b)-2*epsilon)
        root_horizon = 2*u*v//(v-u)
        self.assertEqual(root_horizon**2, 41559421483238400)
        self.assertEqual(root_horizon*(v-u), 2*u*v)
