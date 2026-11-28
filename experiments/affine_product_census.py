"""Best possible affine fits to complete, labeled small semiprime populations."""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import NamedTuple

from scripts.factor import primes_through


RECORD = Path(__file__).resolve().parents[1] / "benchmarks" / "affine-product-census.json"
WIDTHS = (7, 8, 9)
WEIGHTS = ((1, 1), (3, 2))


class Line(NamedTuple):
    slope: Fraction
    intercept: Fraction


def score(line, points, radius):
    return sum(abs(line.slope*n+line.intercept-y) <= radius for n, y in points)


def best_line(points, radius):
    """Maximize closed-strip coverage. Break ties by first anchor n, then slope."""
    if not points or radius < 0:
        raise ValueError("A fit needs at least one point and a nonnegative integer radius")
    points = sorted(points)
    if len({x for x, _ in points}) != len(points):
        raise ValueError("This census requires distinct integer products")
    if len(points) == 1:
        return Line(Fraction(0), Fraction(points[0][1]+radius)), 1
    # Translate any optimal line up until it reaches y_i+radius at an attained
    # input. For that anchor, all remaining coordinates give closed slope intervals.
    # Their endpoint denominators are at most D. Distinct rational endpoints are
    # at least 1/D² apart, so floor(D²*m) preserves all orders and exact ties.
    scale = (points[-1][0]-points[0][0])**2
    best, hits = None, 0
    for n, y in points:
        events = []
        for x, v in points:
            if x == n:
                continue
            if x > n:
                den, lo, hi = x-n, v-y-2*radius, v-y
            else:
                den, lo, hi = n-x, y-v, y+2*radius-v
            events.append((lo*scale//den, 0, lo, den))
            events.append((hi*scale//den, 1, hi, den))
        active = 1
        for _, end, numerator, denominator in sorted(events):
            if end:
                active -= 1
            else:
                # All starts sort before all ends at this exact slope.
                active += 1
                if active > hits:
                    slope = Fraction(numerator, denominator)
                    best, hits = Line(slope, y+radius-slope*n), active
    if score(best, points, radius) != hits:
        raise ArithmeticError("The best line failed an independent exact score")
    return best, hits


def eligible_pairs(bits):
    primes = [p for p in primes_through(2**bits-1) if p >= 2**(bits-1)]
    return [(p, q) for p, q in combinations(primes, 2) if p*q >= 2**(2*bits-1)]


def study():
    cohorts = []
    previous = {}
    for bits in WIDTHS:
        pairs = eligible_pairs(bits)
        count = len(pairs)
        largest = max(q for _, q in pairs)
        shared_pairs = [(p, q) for p, q in pairs if q == largest]
        examples = [dict(n=str(p*q), factors=[str(p), str(q)])
                    for p, q in (shared_pairs[0], shared_pairs[-1])]
        fits = []
        for a, b in WEIGHTS:
            points = [(p*q, a*p+b*q) for p, q in pairs]
            best, hits = best_line(points, 1)
            encoded = Line(Fraction(a, largest), Fraction(b*largest))
            exact = score(encoded, points, 0)
            if exact != len(shared_pairs):
                raise ArithmeticError("The encoded-prime control missed its exact fiber count")
            row = dict(weights=[a, b], slope=str(best.slope), intercept=str(best.intercept),
                       max_within_one=hits, exact_on_best=score(best, points, 0),
                       on_boundary=sum(abs(best.slope*n+best.intercept-y) == 1 for n, y in points),
                       encoded_larger_prime=largest, encoded_exact=exact,
                       encoded_within_one=score(encoded, points, 1))
            if (a, b) in previous:
                # Scale p and q by two, N by four and the target by two. The source
                # width's line is frozen before reading the next width's labels.
                old = previous[a, b]
                transferred = Line(old.slope/2, old.intercept*2)
                row["previous_width_fit"] = dict(source_bits=bits-1,
                    slope=str(transferred.slope), intercept=str(transferred.intercept),
                    within_one=score(transferred, points, 1),
                    within_two=score(transferred, points, 2))
            previous[a, b] = best
            fits.append(row)
        cohorts.append(dict(prime_bits=bits, product_bits=2*bits, pairs=count,
                            shared_prime_examples=examples,
                            anchor_points_per_fit=count, slope_intervals_per_fit=count*(count-1),
                            sorted_endpoints_per_fit=2*count*(count-1), fits=fits))
    return dict(radius=1, cohorts=cohorts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the complete study with the saved receipt")
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECORD.read_text()):
            raise SystemExit("The affine product census differs from the saved receipt")
        print("Verified the six complete affine fits at 7, 8 and 9 prime bits.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
