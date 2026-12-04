"""Integer cutoffs and rational certificates for the finite Schoenfeld windows."""
from fractions import Fraction
from math import isqrt, lcm, prod
import unittest


LOG_TWO_LO = Fraction(693147180, 10**9)
LOG_TWO_HI = Fraction(693147181, 10**9)
PI_LO = Fraction(314159, 100000)


def log_bounds(x):
    """Bracket ln(x) for rational x >= 1 using exact comparisons with powers of 2."""
    precision = 2048
    numerator = x.numerator**precision
    denominator = x.denominator**precision
    power = numerator.bit_length() - denominator.bit_length()
    if denominator << power > numerator:
        power -= 1
    return power * LOG_TWO_LO / precision, (power + 1) * LOG_TWO_HI / precision


def root_upper(x):
    scale = 10**5
    root = isqrt(x.numerator * scale**2 // x.denominator)
    return Fraction(root + 1, scale)


def analytic_bounds(v, rank, canonical):
    points = [Fraction(v, j) for j in range(1, rank + 1)]
    assert min(points) >= Fraction(732, 10)
    error = sum(root_upper(x) * log_bounds(x)[1]**2 / (8 * PI_LO) for x in points)
    base = sum(points)
    log_lo, log_hi = log_bounds(Fraction(v + 2)) if canonical else (0, 0)
    return base + log_lo - error, base + log_hi + error


class PascalDenominatorChebyshevTests(unittest.TestCase):
    # width, r, canonical height?, analytic last-index interval [a,b),
    # exact last fitting index, bit lengths immediately before and after the jump
    CASES = (
        (1024, 2, False, 440, 510, 466, 1016, 1025),
        (1024, 2, True, 436, 506, 465, 1017, 1025),
        (1024, 3, False, 359, 419, 388, 1022, 1031),
        (1024, 3, True, 356, 416, 385, 1023, 1031),
        (2048, 2, False, 888, 1010, 946, 2042, 2052),
        (2048, 2, True, 884, 1005, 940, 2042, 2052),
        (2048, 3, False, 724, 831, 772, 2043, 2052),
        (2048, 3, True, 720, 827, 770, 2044, 2052),
    )

    def test_outward_rational_endpoint_certificates(self):
        for width, rank, scaled, a, b, *_ in self.CASES:
            with self.subTest(width=width, rank=rank, scaled=scaled):
                self.assertLess(analytic_bounds(a, rank, scaled)[1], (width - 1) * LOG_TWO_LO)
                self.assertGreater(analytic_bounds(b, rank, scaled)[0], width * LOG_TWO_HI)

    def test_exact_width_wide_cutoffs(self):
        prefix = [1]
        for k in range(1, 1011):
            prefix.append(lcm(prefix[-1], k))
        for width, rank, scaled, a, b, index, before, after in self.CASES:
            with self.subTest(width=width, rank=rank, scaled=scaled):
                def value(v):
                    return (v + 2 if scaled else 1) * prod(prefix[v//j] for j in range(1, rank+1))

                self.assertLessEqual(a, index)
                self.assertLess(index, b)
                self.assertEqual(value(index).bit_length(), before)
                self.assertEqual(value(index + 1).bit_length(), after)
                self.assertLess(value(index), 2**(width - 1))
                self.assertGreater(value(index + 1), 2**width)

    def test_selected_height_and_independent_fermat_control(self):
        n = 40002400027
        x = isqrt(n) + 1
        gap = isqrt(x*x - n)
        p, q = x - gap, x + gap
        self.assertEqual((p, q, p*q), (200003, 200009, n))
        for prime in (p, q):
            self.assertTrue(all(prime % k for k in range(2, isqrt(prime) + 1)))
        for v, expected in ((8, 10080), (9, 30240), (10, 151200), (11, 1663200)):
            denominator = lcm(*(i*j for i in range(1, v+1) for j in range(1, i)))
            self.assertEqual(denominator, expected)
            self.assertEqual(denominator < p, v <= 10)
            self.assertEqual((v+2)*denominator < p, v <= 8)


if __name__ == "__main__":
    unittest.main()
