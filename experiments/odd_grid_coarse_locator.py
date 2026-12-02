"""Replay two bounded partial-grid observations with certified dyadic Fourier inputs."""

import argparse
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

from experiments.projective_word_moments import jacobi
from experiments.salie_reference import cosine_bounds

RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'odd-grid-coarse-locator.json'
GRID = 65_537
INPUT = 600_550_121
SITES = (12, 16)
WEIGHT_DEN = 256
PHASE_DEN = 1024
BITS = 128
SCALE = 1 << BITS


def rounded_interval(low, high, denominator):
    """Certify a dyadic rounded value, allowing one unit of absolute error."""
    numerator = round((low + high) * denominator / 2)
    if not Fraction(numerator - 1, denominator) <= low <= high <= Fraction(numerator + 1, denominator):
        raise ArithmeticError('The enclosure is too wide for the stated error')
    return numerator


def shared_readings():
    """Evaluate every signed Jacobi term once for both fixed cutoffs."""
    totals = [0]
    cutoff = previous = 0
    nonunits = 0
    for j in range(1, max(SITES) + 1):
        previous, cutoff = cutoff, j * INPUT // GRID
        total = totals[-1]
        for position in range(previous + 1, cutoff + 1):
            term = jacobi(position, INPUT)
            total += term
            nonunits += term == 0
        totals.append(total)
    return totals, dict(signed_jacobi_evaluations=cutoff, zero_terms=nonunits,
                        stored_signed_prefix_totals=len(totals)-1)


def observe(jmax, totals):
    """Build the coarse cells using only the supplied bits and public data."""
    length = 4 * GRID // jmax + 1
    k = 256 * jmax
    raw = [value % 2 for value in totals[:jmax+1]]
    public = INPUT % (2 * GRID)
    word = [(bit - j * public // GRID - j // GRID) % 2 for j, bit in enumerate(raw)]
    weights = [WEIGHT_DEN * length**2]
    for j in range(1, jmax+1):
        num_low, num_high = cosine_bounds(j*length, GRID, BITS)
        den_low, den_high = cosine_bounds(j, GRID, BITS)
        if not (den_high < SCALE and num_high <= SCALE):
            raise ArithmeticError('The geometric quotient needs a positive denominator')
        low = Fraction(SCALE-num_high, SCALE-den_low)
        high = Fraction(SCALE-num_low, SCALE-den_high)
        weight = rounded_interval(low, high, WEIGHT_DEN)
        weights.append(-weight if word[j] else weight)

    # The imaginary parts cancel between j and -j. The same cosine table,
    # shifted by k/4, also certifies each imaginary phase coordinate.
    phases = []
    for m in range(k):
        low, high = cosine_bounds(m, k, BITS)
        phases.append(rounded_interval(Fraction(low, SCALE), Fraction(high, SCALE), PHASE_DEN))
    threshold = 5 * GRID * length * WEIGHT_DEN * PHASE_DEN
    zero_term = weights[0] * PHASE_DEN
    kept = set()
    for m in range(k):
        score = zero_term + 2 * sum(weights[j] * phases[(j*m) % k] for j in range(1, jmax+1))
        if 64 * abs(score) >= threshold:
            kept.add(m)

    # Exercise the actual interval enumeration, including the public floor
    # test at the ends. Each exact bucket has disjoint phase indices.
    exact_indices = 0
    for m in kept:
        low = m * GRID // k
        high = low + GRID // k + 1
        exact_indices += sum(k * x // GRID == m for x in range(low, min(GRID-1, high)+1))
    row = dict(sites=jmax, last_character=jmax*INPUT//GRID, length=length, bins_scored=k,
               raw=''.join(map(str, raw[1:])), normalized=''.join(map(str, word[1:])),
               kept_bins=len(kept), conservative_indices_per_bin=GRID//k+2,
               conservative_slots_before_clipping=len(kept)*(GRID//k+2),
               exact_phase_indices=exact_indices, weight_cosine_enclosures=2*jmax,
               phase_cosine_enclosures=k, positive_weighted_cosine_products=k*jmax,
               general_complex_score_terms=k*(2*jmax+1))
    return row, kept


def check_labels(row, kept, p, q):
    """Use the selected example's labels only after the observation is complete."""
    if p*q != INPUT or not all(n % t for n in (GRID, p, q) for t in range(2, isqrt(n)+1)):
        raise ArithmeticError('Invalid labeled control')
    jmax, length, k = row['sites'], row['length'], row['bins_scored']
    reference = ''.join(str(((j*p % GRID) + (j*q % GRID)) % 2) for j in range(1, jmax+1))
    if reference != row['normalized']:
        raise ArithmeticError('Signed Jacobi readings do not match the residue columns')
    near = [r for r in (p, q) if min(r % GRID, (-r) % GRID) < length]
    hits = {}
    for kind, frequency in (('difference', (p-q) % GRID), ('sum', (p+q) % GRID)):
        phase_index = frequency * pow(2, -1, GRID) % GRID
        cell = k * phase_index // GRID
        hits[kind] = dict(frequency=frequency, phase_index=phase_index, cell=cell, retained=cell in kept)
    if not near and not any(hit['retained'] for hit in hits.values()):
        raise ArithmeticError('The generic row lost both certified alternatives')
    return dict(near_zero_ending_residues=near, alternatives=hits)


def study():
    totals, scan = shared_readings()
    rows = []
    for jmax in SITES:
        row, kept = observe(jmax, totals)
        row['label_check'] = check_labels(row, kept, 20_011, 30_011)
        rows.append(row)
    return dict(product=str(INPUT), selected_primes=['20011', '30011'], denominator=GRID,
                shared_scan=scan, signed_prefix_totals=totals[1:],
                retention_rule='64 times absolute approximate score >= 5*d*L',
                certified_absolute_score_error='d*L/64',
                weight_absolute_error='1/256', phase_coordinate_absolute_error='1/1024',
                interval_precision_bits=BITS, observations=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('The bounded coarse-grid receipt differs')
        print('Verified both partial-grid branches and their rounded frequency cells.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
