"""Measure fixed narrow rational ratio intervals against complete small prime populations."""

import json
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from typing import NamedTuple

from experiments.quotient_strip_neighbor_certificate import factor_range, trace_range
from scripts.factor import primes_through


FIXTURE = Path(__file__).resolve().parents[1]/'benchmarks/quotient-strip-early-coverage.json'
CAP = 16
RADIUS = Fraction(1, 1024)
WIDTHS = (8, 10, 12, 14)


class Bin(NamedTuple):
    a: int
    b: int
    lo: Fraction
    hi: Fraction

    def partners(self, p):
        lower = (p*self.lo.numerator + self.lo.denominator-1)//self.lo.denominator
        upper = p*self.hi.numerator//self.hi.denominator
        return lower, upper

    def enclosure(self, n):
        # z² = 4abN + N(a-b*rho)²/rho. The minimum is at a/b;
        # on a symmetric interval the lower-ratio endpoint gives the maximum.
        floor_low_sq = 4*self.a*self.b*n
        excess = n*self.b**2*RADIUS**2/self.lo
        return isqrt(floor_low_sq-1)+1, isqrt(floor_low_sq + excess.numerator//excess.denominator)


def bins():
    centers = sorted(Fraction(a,b) for b in range(1,CAP+1) for a in range(b+1,2*b) if gcd(a,b)==1)
    rows = [Bin(c.numerator,c.denominator,c-RADIUS,c+RADIUS) for c in centers]
    if rows[0].lo <= 1 or rows[-1].hi >= 2 or any(x.hi >= y.lo for x,y in zip(rows,rows[1:])):
        raise ArithmeticError('Public intervals must be strictly separated inside (1,2)')
    return rows


def counts(eligible, covered):
    return dict(eligible=eligible, covered=covered, share=str(Fraction(covered,eligible)))


def integer_census(bits, rows):
    """Matched integer-coordinate model. Count partner intervals without listing pairs."""
    limit = 1 << bits
    threshold = limit*limit//2
    all_pairs = full_pairs = all_hits = full_hits = 0
    for p in range(limit//2,limit):
        cutoff = max(p+1,(threshold+p-1)//p)
        all_pairs += limit-p-1
        full_pairs += max(0,limit-cutoff)
        for row in rows:
            low, high = row.partners(p)
            high = min(high,limit-1)
            all_hits += max(0,high-max(low,p+1)+1)
            full_hits += max(0,high-max(low,cutoff)+1)
    if bits == WIDTHS[0]:
        direct = [(p,q) for p,q in combinations(range(limit//2,limit),2) if any(
            RADIUS.denominator*abs(row.a*p-row.b*q) <= RADIUS.numerator*row.b*p for row in rows)]
        if len(direct) != all_hits or sum(p*q>=threshold for p,q in direct) != full_hits:
            raise ArithmeticError('Independent integer-coordinate census disagreed with interval counts')
    return dict(all_pairs=counts(all_pairs,all_hits), full_product=counts(full_pairs,full_hits))


def prime_census(bits, rows, primes):
    limit = 1 << bits
    threshold = limit*limit//2
    full_pairs = all_hits = full_hits = 0
    occupied, full_occupied = set(), set()
    first_hits = []
    for i,p in enumerate(primes):
        full_start = bisect_left(primes,(threshold+p-1)//p,i+1)
        full_pairs += len(primes)-full_start
        for j,row in enumerate(rows):
            low,high = row.partners(p)
            start = bisect_left(primes,low,i+1)
            stop = bisect_right(primes,high,start)
            for index in range(start,stop):
                q = primes[index]
                n = p*q
                if RADIUS.denominator*abs(row.a*p-row.b*q) > RADIUS.numerator*row.b*p:
                    raise ArithmeticError('Bisection included a ratio outside its closed bin')
                # Only N and the public row go into the real enclosure.
                z = row.a*p + row.b*q
                if row.enclosure(n) != (z,z):
                    raise ArithmeticError('Covered pair does not have a unique integer trace')
                occupied.add(j)
                all_hits += 1
                if index >= full_start:
                    full_occupied.add(j)
                    full_hits += 1
                    if len(first_hits) < 2:
                        first_hits.append((p,q,j))
    if bits == WIDTHS[0]:
        # Independent pointwise membership oracle for the smallest complete cohort.
        direct = [(p,q) for p,q in combinations(primes,2) if any(
            abs(row.a*p-row.b*q)*RADIUS.denominator <= row.b*p for row in rows)]
        if len(direct) != all_hits or sum(p*q>=threshold for p,q in direct) != full_hits:
            raise ArithmeticError('Independent prime-pair census disagreed with bisection')
    bound = limit*CAP*RADIUS**2/4
    if bound >= 1:
        raise ArithmeticError('The common real width bound no longer implies a single label')
    return dict(primes=len(primes), all_pairs=counts(len(primes)*(len(primes)-1)//2,all_hits),
                full_product=counts(full_pairs,full_hits), occupied_bins=len(occupied),
                full_product_occupied_bins=len(full_occupied), verified_singletons=all_hits,
                strict_trace_width_bound=str(bound)), first_hits


def example(rows, first_hits):
    first_p,first_q,_ = first_hits[0]
    if first_p*first_q != 32881:
        raise ArithmeticError('The first covered product in the fixed order changed')
    p,q,hit = first_hits[1]
    n = p*q
    # Enumerate all public rows for this worked product before checking its known trace.
    enclosures = []
    rounded = []
    for row in rows:
        enclosures.append(row.enclosure(n))
        xl,xh = factor_range(n,row.lo,row.hi)
        rounded.append(trace_range(n,row.a,row.b,xl,xh,Counter(),'trace') if xl<=xh else (1,0))
    row = rows[hit]
    z = row.a*p+row.b*q
    if enclosures[hit] != (z,z) or rounded[hit] != (z,z):
        raise ArithmeticError('Independent inward-rounded enclosure lost the worked example')
    return dict(selection='Second full-product hit ordered by (prime width,p,q). The first, 32881, already has a benchmark.',
                first_covered_product=str(first_p*first_q),
                product=str(n), expected_factors=[str(p),str(q)], bin=hit, weights=[row.a,row.b],
                endpoints=[str(row.lo),str(row.hi)], ratio=str(Fraction(q,p)), unique_trace=z,
                squared_gap=z*z-4*row.a*row.b*n, bins_visited=len(rows),
                labels_before_coordinate_rounding=sum(max(0,h-l+1) for l,h in enclosures),
                labels_after_coordinate_rounding=sum(max(0,h-l+1) for l,h in rounded))


def study():
    rows = bins()
    covered_length = sum(row.hi-row.lo for row in rows)
    all_primes = primes_through((1<<max(WIDTHS))-1)
    cohorts = {}
    examples = []
    for bits in WIDTHS:
        primes = [p for p in all_primes if p.bit_length()==bits]
        measured, first = prime_census(bits,rows,primes)
        if not examples:
            examples = first
        cohorts[str(bits)] = dict(prime_pairs=measured, matched_integer_pairs=integer_census(bits,rows))
    return dict(selection='Before examining primes, take all reduced centers a/b strictly between 1 and 2, b from 1 through 16, in increasing ratio order. Each closed bin has radius 1/1024, with weights (a,b).',
                models='Uniform ratio length uses Lebesgue length in [1,2]. The two finite populations count distinct ordered-by-size coordinates p<q of the same declared bit width, once per pair. The full-product subset requires exactly twice that bit width in p*q. The matched integer model includes composite and prime coordinates. Prime lists are evaluation inputs.',
                trace='Every covered prime pair is checked against the integer enclosure of the whole unrounded ratio interval using only N and the public weights for its endpoints. Its true weighted sum must be the sole integer. The independent width bound is sqrt(N)*b*radius^2/4. No interval membership oracle is assumed for a new product.',
                radius=str(RADIUS), denominator_cap=CAP, bins=len(rows), exact_union_length=str(covered_length),
                cohorts=cohorts, worked_example=example(rows,examples))


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Early ratio-coverage populations differ from the expected counts')
    print('Verified disjoint ratio length, complete bounded prime populations and occupied singleton enclosures.')
