"""Small fixed controls for the opposite-sign Euler correction.

Only the final assertions use supplied factors. Direct Hurwitz and log-Gamma
sums visit one entire period. These floating-point controls do not certify
complex analytic error bounds.
"""

import cmath
from fractions import Fraction
from math import asin, factorial, fsum, gcd, isqrt, lgamma, log, pi, sin, sinh, sqrt


def chi_four(a):
    return (0, 1, 0, -1)[a % 4]


def chi_minus_eight(a):
    return (0, 1, 0, 1, 0, -1, 0, -1)[a % 8]


def choose_character(n):
    """Select an odd real character using the small positive input alone."""
    if n % 4 == 3:
        return 4, chi_four
    if chi_minus_eight(n) == -1:
        return 8, chi_minus_eight
    for ell in range(3, 100, 2):
        if any(ell % d == 0 for d in range(3, isqrt(ell) + 1, 2)):
            continue

        def local(a, ell=ell):
            symbol = pow(a % ell, (ell - 1) // 2, ell)
            return -1 if symbol == ell - 1 else symbol

        if local(n) == -1:
            if ell % 4 == 3:
                return ell, local
            return 4 * ell, lambda a: chi_four(a) * local(a)
    raise ValueError("the fixed small control exhausted its character table")


def hurwitz(s, a):
    """Euler–Maclaurin with 16 initial terms and six Bernoulli corrections."""
    h = 16
    x = h + a
    value = sum((a + j) ** -s for j in range(h))
    value += x ** (1 - s) / (s - 1) + x ** -s / 2
    pochhammer = s
    for k, bernoulli in enumerate((1/6, -1/30, 1/42, -1/30, 5/66, -691/2730), 1):
        value += bernoulli * pochhammer * x ** (-s - 2*k + 1) / factorial(2*k)
        pochhammer *= (s + 2*k - 1) * (s + 2*k)
    return value


def evaluate(n):
    m, chi = choose_character(n)
    upper = m * n
    assert chi(-1) == chi(n) == -1
    base = [(a, chi(a)) for a in range(1, m) if chi(a)]
    lifted = [(a, chi(a)) for a in range(1, upper) if gcd(n, a) == 1 and chi(a)]
    assert sum(c for _, c in lifted) == sum(a*c for a, c in lifted) == 0
    base_zero = Fraction(-sum(a*c for a, c in base), m)
    induced_derivative = fsum(c*lgamma(a/upper) for a, c in lifted)
    t = 2*pi/log(n)
    s = t*1j

    def l_value(level, terms):
        parts = [c * hurwitz(s, a/level) for a, c in terms]
        return cmath.exp(-s*log(level)) * complex(
            fsum(v.real for v in parts), fsum(v.imag for v in parts)
        )

    quotient = l_value(upper, lifted) / l_value(m, base)
    return m, len(lifted), quotient, induced_derivative / (2 * float(base_zero))


def control():
    cases = [(11, 13), (13, 23), (7, 11), (11, 19), (29, 53), (79, 137)]
    conductors = set()
    for p, q in cases:
        assert all(r > 1 and all(r % a for a in range(2, isqrt(r)+1)) for r in (p, q))
        n = p*q
        m, terms, quotient, log_label = evaluate(n)
        _, chi = choose_character(n)
        plus, minus = (p, q) if chi(p) == 1 else (q, p)
        assert chi(plus) == 1 and chi(minus) == -1
        t = 2*pi/log(n)
        expected = 2j*sin(t*(log(minus)-log(plus))/2)
        gap = 2*round(sqrt(n)*sinh(asin(abs(quotient.imag)/2)/t))
        assert gap == q-p
        assert abs(quotient-expected) < 1e-8
        assert abs(log_label-log(plus)) < 1e-10
        print(f"N={n} conductor={m} level={m*n} nonzero_terms={terms} "
              f"imag={quotient.imag:+.12g} log_label={log_label:.12g} "
              f"rounded_gap={gap} labeled_factor={plus} fermat_midpoints={(p+q)//2-isqrt(n)}")
        conductors.add(m)
    assert conductors == {3, 4, 8, 20}


if __name__ == "__main__":
    control()
