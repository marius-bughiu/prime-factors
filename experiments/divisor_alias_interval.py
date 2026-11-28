"""Read a finite proper-divisor polynomial on the additive Fourier grids of 35 and 77."""

import argparse
import json
from fractions import Fraction
from math import ceil, factorial, gcd, isqrt
from pathlib import Path


RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "divisor-alias-interval.json"
# The original classroom product and the next distinct balanced semiprime with p,q > 3.
PRODUCTS = (35, 77)
# These fixed grids use the vanishing off-target coefficients proved in Lean.
PHASE_GRIDS = {35: (24, 13), 77: (60, 43)}
SCALE = 10**9
ROUND_TO = 20
SAMPLE_BUDGET = 14
PI_LOW = Fraction(3141592, 10**6)
PI_HIGH = Fraction(3141593, 10**6)
PI_MID = (PI_LOW + PI_HIGH) / 2
COEFFICIENTS = [Fraction((-1)**i, factorial(2*i)) for i in range(13)]

# Reflection brings the angle into [0, π]. The cosine derivative is bounded by
# one, the degree-25 Taylor polynomial ends at degree 24, and |angle| < 4.
COSINE_ERROR = (PI_HIGH - PI_LOW)/2 + Fraction(4**26, factorial(26)) + Fraction(1, 2*SCALE)


def atan_bounds(denominator, count):
    """Adjacent alternating partial sums enclose arctan(1/denominator)."""
    partial = sum(Fraction((-1)**k, (2*k+1)*denominator**(2*k+1)) for k in range(count))
    following = partial + Fraction((-1)**count, (2*count+1)*denominator**(2*count+1))
    return min(partial, following), max(partial, following)


def verify_pi():
    # If A=atan(1/5), tan(2A)=5/12 < 1, hence 4A is in (0,pi/2).
    # Subtracting atan(1/239) stays in that quadrant and gives tangent one.
    x, y = Fraction(1, 5), Fraction(1, 239)
    double = 2*x/(1-x*x)
    four = 2*double/(1-double*double)
    if not (0 < y < x < 1 and 0 < double < 1 and (four-y)/(1+four*y) == 1):
        raise ArithmeticError("Machin's tangent identity or its quadrant check failed")
    a, b = atan_bounds(5, 6), atan_bounds(239, 2)
    low, high = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    if not PI_LOW < low < high < PI_HIGH:
        raise ArithmeticError("The rational Machin bound does not certify the cosine table")
    return dict(pi_lower=str(low), pi_upper=str(high),
                cosine_table_bracket=[str(PI_LOW), str(PI_HIGH)],
                atan_terms_including_next=[7, 3])


def cosine_entry(k, n):
    angle_squared = (2*PI_MID*k/n)**2
    value = COEFFICIENTS[-1]
    for coefficient in reversed(COEFFICIENTS[:-1]):
        value = value*angle_squared + coefficient
    return round(SCALE*value)


def grid_centers(n, period, shift):
    """Evaluate Re(w^(j*shift) H(w^j)) directly for one half of the grid."""
    terms = [(a, (a*b+shift) % period) for a in range(2, 2*n+1) for b in range(2, 4*n//a+1)]
    mass = sum(a for a, _ in terms)
    half = period//2+1
    cosines = [cosine_entry(k, period) for k in range(half)]
    centers = []
    for j in range(half):
        total = 0
        for a, exponent in terms:
            k = (j*exponent) % period
            total += a*cosines[min(k, period-k)]
        centers.append(Fraction(total, SCALE))
    work = dict(polynomial_degree=4*n, ordered_terms=len(terms), coefficient_mass=mass,
                real_readings=half, cosine_table_entries=half, rational_horner_steps=12*half,
                weighted_additions=half*len(terms))
    return centers, mass*COSINE_ERROR, work


def quantize(centers, table_error, quantum):
    samples = [quantum*round(center/quantum) for center in centers]
    error = max(abs(center-y) for center, y in zip(centers, samples)) + table_error
    return samples, error


def observe(n):
    """Construct the original four-alias readings using only n."""
    if n < 2 or gcd(n, 6) != 1:
        raise ValueError("The four-alias identity requires n > 1 coprime to 6")
    centers, table_error, work = grid_centers(n, n, 0)
    samples, error = quantize(centers, table_error, ROUND_TO)
    if error > SAMPLE_BUDGET:
        raise ArithmeticError("A rounded reading exceeded its certified error budget")
    return samples, error, work


def mirrored_mean(period, samples):
    if period <= 0 or len(samples) != period//2+1:
        raise ValueError("Expected one real reading per conjugate pair")
    total = samples[0]+2*sum(samples[1:])
    # For even periods the Nyquist position is its own conjugate.
    if period % 2 == 0:
        total -= samples[-1]
    return Fraction(total, period)


def even_bounds(center, error):
    return 2*ceil((center-error)/2), 2*((center+error)//2)


def reconstruct(n, samples, error):
    """Assume n is the product of distinct odd primes. Every sample may err by ±error."""
    if n < 2 or gcd(n, 6) != 1 or error < 0:
        raise ValueError("Expected an odd grid coprime to 6 and one nonnegative error bound")
    mean = mirrored_mean(n, samples)
    # At n,2n,3n,4n the proper-divisor coefficients sum to 15(p+q)+5n+11.
    center = (mean-5*n-11)/15
    first, last = even_bounds(center, Fraction(error, 15))
    return mean, center, first if first == last else None


def split_from_sum(n, candidate):
    if candidate is None:
        return None
    discriminant = candidate**2-4*n
    if discriminant < 0:
        return None
    root = isqrt(discriminant)
    if root*root != discriminant or (candidate-root) % 2:
        return None
    p, q = (candidate-root)//2, (candidate+root)//2
    return (p, q) if 1 < p < q and p*q == n else None


def collect(n):
    samples, error, work = observe(n)
    mean, center, candidate = reconstruct(n, samples, SAMPLE_BUDGET)
    factors = split_from_sum(n, candidate)
    if factors is None:
        raise ArithmeticError("The interval yielded no verified split")
    # Independent, post-read comparison under the same gcd(n,6)=1 input promise.
    trial_remainders = 0
    for d in range(5, isqrt(n)+1, 2):
        trial_remainders += 1
        if n % d == 0:
            break
    else:
        raise ArithmeticError("The independent odd-divisor scan found no split")
    if (d, n//d) != factors:
        raise ArithmeticError("The direct scan disagrees with the interval certificate")
    work.update(discriminant_square_roots=1, direct_trial_bound_square_roots=1,
                direct_trial_remainders=trial_remainders, direct_quotient_divisions=1)
    return dict(n=str(n), observations=samples, sample_error_upper_milli=ceil(1000*error),
                observed_mean=str(mean), sum_center=str(center), sum_radius=str(Fraction(SAMPLE_BUDGET, 15)),
                proposed_sum=candidate, factors=[str(v) for v in factors], work=work)


def phase_control(n, period, shift):
    if (n+shift) % period:
        raise ValueError("The chosen bin must contain n")
    # Only the off-target indices are inspected for primality. Their proper
    # divisor coefficients vanish, independently of the factorization of n.
    other = [d for d in range(2+((-shift-2) % period), 4*n+1, period) if d != n]
    remainders = 0
    for d in other:
        for t in range(2, isqrt(d)+1):
            remainders += 1
            if d % t == 0:
                raise ValueError("Nonzero off-target proper-divisor coefficient")
    centers, table_error, work = grid_centers(n, period, shift)
    runs = []
    for quantum, budget in ((1, Fraction(3, 4)), (ROUND_TO, SAMPLE_BUDGET)):
        samples, error = quantize(centers, table_error, quantum)
        if error > budget:
            raise ArithmeticError("Phase-weighted reading exceeded its error budget")
        mean = mirrored_mean(period, samples)
        least, biggest = even_bounds(mean, budget)
        proposed = least if least == biggest else None
        factors = split_from_sum(n, proposed)
        if quantum == 1 and factors is None:
            raise ArithmeticError("Nearest-unit readings did not certify the product")
        runs.append(dict(rounding_multiple=quantum, observations=samples,
                         sample_error_upper_milli=ceil(1000*error), certified_radius=str(budget),
                         observed_mean=str(mean), mean_only_even_bounds=[least, biggest],
                         mean_only_even_count=max(0, (biggest-least)//2+1),
                         proposed_sum=proposed, factors=[str(v) for v in factors] if factors else None,
                         discriminant_square_roots=int(proposed is not None and proposed**2 >= 4*n)))
    work.update(off_target_primality_square_roots=len(other), off_target_trial_remainders=remainders)
    return dict(n=str(n), period=period, shift=shift, off_target_prime_indices=other,
                work_for_both_roundings=work, runs=runs)


def study():
    pi = verify_pi()
    return dict(products=[collect(n) for n in PRODUCTS], rounding_multiple=ROUND_TO,
                uniform_sample_budget=SAMPLE_BUDGET, machins_formula=pi,
                phase_grids=[phase_control(n, *PHASE_GRIDS[n]) for n in PRODUCTS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the saved observations and factors")
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit("The four-alias interval receipt differs from the replay")
        print("Verified the pi bracket, full and phase-weighted grids, and both factor sums for 35 and 77.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
