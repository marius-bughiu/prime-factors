"""Two bounded public-input checks for paired signed Euler samples.

The Euler–Maclaurin calculation uses floating point. Its error is checked
against the recovered factors only after decoding, not certified a priori.
"""
import cmath
from math import asin, ceil, exp, floor, fsum, gcd, isqrt, log, pi, sin, sqrt

from experiments.opposite_euler_boundary import chi_four, hurwitz


B, K = 16, 2
SCALE = 8*B
HEIGHTS = tuple(t for i in range(K) for t in (B**i, 2*B**i))


def l_value(t, level, terms):
    s = t*1j
    parts = [sign*hurwitz(s, a/level) for a, sign in terms]
    return cmath.exp(-s*log(level))*complex(
        fsum(v.real for v in parts), fsum(v.imag for v in parts)
    )


def measure(n):
    """Build the public mask once, keeping only the Boolean gcd decision."""
    assert chi_four(n) == -1
    base = [(a, chi_four(a)) for a in range(1, 4)]
    base = [(a, c) for a, c in base if c]
    level = 4*n
    lifted = []
    for a in range(1, level):
        sign = chi_four(a)
        if gcd(n, a) == 1 and sign:
            lifted.append((a, sign))

    readings = {}
    for t in HEIGHTS:
        quotient = l_value(t, level, lifted)/l_value(t, 4, base)
        center = t*log(n)/2
        y = sin(center) - (cmath.exp(1j*center)*quotient).imag/2
        readings[t] = round(SCALE*y)

    sums = len(HEIGHTS)*(len(lifted)+len(base))
    print(f"N={n} level={level} gcd_tests={level-1} character_calls={1+3+level-1} "
          f"base_terms={len(base)} induced_terms={len(lifted)} "
          f"L_values={2*len(HEIGHTS)} Hurwitz_sums={sums} "
          f"initial_terms={16*sums} Bernoulli_corrections={6*sums}")
    return readings


def restrict(intervals, t, code):
    """Intersect each interval with both inverse sine branches in every relevant turn."""
    lo = asin(max(-1, (code-1)/SCALE))
    hi = asin(min(1, (code+1)/SCALE))
    out = []
    for a, b in intervals:
        for u, v in ((lo, hi), (pi-hi, pi-lo)):
            start = ceil((t*a-v)/(2*pi))
            stop = floor((t*b-u)/(2*pi))
            for j in range(start, stop+1):
                left = max(a, (u+2*pi*j)/t)
                right = min(b, (v+2*pi*j)/t)
                if left <= right:
                    out.append((left, right))
    return out


def recover(n):
    readings = measure(n)
    print(f"heights={HEIGHTS} readings={tuple(readings.values())}/{SCALE}")
    a, b = -pi/6, pi/6
    hulls = []
    for i in range(K):
        t = B**i
        parts = restrict([(a, b)], t, readings[t])
        parts = restrict(parts, 2*t, readings[2*t])
        assert parts
        a, b = min(u for u, _ in parts), max(v for _, v in parts)
        hulls.append((a, b))
        bound = pi/(3*B**(i+1))
        assert b-a <= bound
        print(f"round={i+1} width={b-a:.12g} bound={bound:.12g} "
              f"minus_factor_interval=[{sqrt(n)*exp(a):.9f}, {sqrt(n)*exp(b):.9f}]")

    lower = sqrt(n)*exp(a)
    q = 2*floor((lower+0.5)/2)+1
    p, remainder = divmod(n, q)
    assert not remainder and 1 < q < n
    return (p, q), readings, hulls


def control(n, expected):
    (p, q), readings, hulls = recover(n)
    assert (p, q) == expected
    assert chi_four(p) == 1 and chi_four(q) == -1
    assert max(p, q) <= min(2*min(p, q), B**K)
    phase = (log(q)-log(p))/2
    assert all(a <= phase <= b for a, b in hulls)
    error = max(abs(sin(t*phase)-code/SCALE) for t, code in readings.items())
    assert error <= 1/SCALE
    print(f"plus={p} minus={q} max_error={error:.12g} "
          f"fermat_midpoints={(p+q)//2-isqrt(n)}")


if __name__ == "__main__":
    control(8611, (109, 79))
    control(39407, (157, 251))
