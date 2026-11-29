"""Certify two real quadratic class numbers and their rounded hR observations."""

from fractions import Fraction
from math import isqrt
import json


def jacobi(a, n):
    """Jacobi symbol for odd positive n, including n = 1."""
    assert n > 0 and n % 2
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        n, a = a, n % a
    return sign if n == 1 else 0


def log_near_one(value):
    """Bound log(value) for 1 <= value <= 2 with twelve positive terms."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    terms = 12
    lower = 2 * sum(z ** (2*j+1) / (2*j+1) for j in range(terms))
    tail = 2 * z ** (2*terms+1) / ((2*terms+1) * (1-z*z))
    return lower, lower + tail


def log_interval(lower, upper):
    shift = lower.numerator.bit_length() - lower.denominator.bit_length()
    if 2**shift > lower:
        shift -= 1
    log_two = log_near_one(Fraction(2))
    return (shift * log_two[0] + log_near_one(lower / 2**shift)[0],
            shift * log_two[1] + log_near_one(upper / 2**shift)[1])


def decimal_bounds(lower, upper, places):
    scale = 10**places

    def render(n):
        return f"{n // scale}.{n % scale:0{places}d}"

    return [render(int(lower * scale)), render(-((-upper * scale) // 1))]


def certify(p, q, y_limit):
    assert p != q and all(v > 2 and all(v % j for j in range(2, isqrt(v) + 1))
                          for v in (p, q))
    n = p * q
    d = 2*n
    disc = 4*d
    assert n % 16 == 9 and d % 4 == 2

    # A larger coefficient cannot produce a smaller positive unit, since
    # |unit - 2*y*sqrt(d)| < 1 and successive centers are 2*sqrt(d) apart.
    solutions = []
    for y in range(1, y_limit + 1):
        for norm in (-1, 1):
            square = d*y*y + norm
            x = isqrt(square)
            if x*x == square:
                solutions.append((x, y, norm))
    assert len(solutions) == 1
    x, y, norm = solutions[0]

    denominator = 10**8
    root_lower = Fraction(isqrt(d * denominator**2), denominator)
    root_upper = root_lower + Fraction(1, denominator)
    regulator_lo, regulator_hi = log_interval(x + y*root_lower, x + y*root_upper)

    partial = peak = 0
    l_sum = Fraction()
    for a in range(1, disc + 1):
        character = jacobi(disc, a) if a % 2 else 0
        partial += character
        peak = max(peak, abs(partial))
        l_sum += Fraction(character, a)
    assert partial == 0
    # Summation by parts from a whole period gives |L(1,chi)-l_sum| <= peak/disc.
    tail = Fraction(peak, disc)
    h_lo = root_lower * (l_sum - tail) / regulator_hi
    h_hi = root_upper * (l_sum + tail) / regulator_lo
    h = -(-h_lo // 1)
    assert h == h_hi // 1
    value_lo, value_hi = h*regulator_lo, h*regulator_hi
    nearest = (value_lo*10 + Fraction(1, 2)) // 1
    assert nearest == (value_hi*10 + Fraction(1, 2)) // 1
    return {
        "N": str(n), "D": str(disc), "N_mod_16": n % 16,
        "unit_x": x, "unit_y": y, "unit_norm": norm, "tested_unit_coefficients": y_limit,
        "character_period_terms": disc, "maximum_partial_sum": peak,
        "class_number_bounds": decimal_bounds(h_lo, h_hi, 3), "ordinary_class_number": h,
        "hR_bounds": decimal_bounds(value_lo, value_hi, 9),
        "hR_nearest_tenth": f"{nearest // 10}.{nearest % 10}",
        "four_divides": h % 4 == 0,
    }, value_lo, value_hi


def report():
    controls = []
    for p, q, limit in ((3, 19, 96), (5, 53, 1)):
        row, lower, upper = certify(p, q, limit)
        assert Fraction(1525, 100) < lower <= upper < Fraction(1535, 100)
        controls.append(row)
    return {"scope": "Two selected squarefree semiprimes, ordinary maximal-order class numbers",
            "controls": controls}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
