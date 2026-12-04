"""Finite measurements and precision budgets for fixed small prime pairs."""

import cmath
from math import acos, ceil, cos, cosh, floor, fsum, gcd, isqrt, log, log2, pi, sin, sinh, sqrt

from experiments.opposite_euler_boundary import hurwitz


def observe(n):
    """Approximate L(it, principal mod n)/zeta(it) over one public period."""
    s = 2j*pi/log(n)
    terms = [hurwitz(s, a/n) for a in range(1, n) if gcd(n, a) == 1]
    total = complex(fsum(v.real for v in terms), fsum(v.imag for v in terms))
    reading = cmath.exp(-s*log(n)) * total / hurwitz(s, 1)
    return reading, len(terms)


def shortlist(n, measured, budget):
    """Round the measurement to a coarser dyadic grid before using it."""
    d = log(2)/2
    t = 2*pi/log(n)
    slope = t*sin(t*d)/sinh(d)
    tolerance = 2*budget*slope/sqrt(n)
    # Reserve one bit for the numerical error in the starting measurement.
    digits = ceil(-log2(2*tolerance))+1
    reading = round(measured*(2**digits))/(2**digits)
    phase = acos(max(cos(t*d), min(1.0, (reading-2)/2))) / t
    center = sqrt(n)*cosh(phase)
    parity = ((n+1)//2) % 2
    last = floor((center+budget-parity)/2)
    midpoints = [2*i+parity for i in range(last-budget+1, last+1)]
    return midpoints, digits, reading, tolerance


def first_square(n, midpoints):
    for count, a in enumerate(midpoints, 1):
        if a*a >= n:
            difference = isqrt(a*a-n)
            if difference*difference == a*a-n:
                return count, (a-difference, a+difference)
    return None, ()


def control():
    for p, q in [(79, 137), (199, 383)]:
        n = p*q
        measured, terms = observe(n)
        recovered = first_square(n, range(isqrt(n)+1, (n+1)//2+1))
        m = (p+q)//2
        assert recovered == (m-isqrt(n), (p, q))
        first = isqrt(n)+1
        parity = ((n+1)//2) % 2
        parity_cost, factors = first_square(n, range(first+(parity-first)%2, m+1, 2))
        assert factors == (p, q)
        exact = 2+2*cos(pi*log(q/p)/log(n))
        assert abs(measured-exact) < 1e-8
        print(f"N={n} level={n} nonzero_terms={terms} quotient={measured.real:.12g} "
              f"fermat={recovered[0]} parity_fermat={parity_cost}")
        for budget in (1, 2, 4, 8):
            grid, digits, reading, tolerance = shortlist(n, measured.real, budget)
            reached, factors = first_square(n, grid)
            assert abs(reading-exact) < tolerance
            assert len(grid) == budget and factors == (p, q)
            print(f"  budget={budget} fraction_bits={digits} reading={reading:.9g} "
                  f"midpoints={grid} square_test={reached}")


if __name__ == "__main__":
    control()
