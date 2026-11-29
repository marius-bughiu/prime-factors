"""Bounded affine interpolation on positive-grid raw words over the two-element field."""

import argparse
import json
from math import gcd
from pathlib import Path

from experiments.regulator_trace_controls import jacobi


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'positive-grid-affine-rank.json'
WIDTHS = (8, 16, 32, 64, 128, 256, 512, 1024)


def sites(width):
    return tuple(b for b in range(1, width//2, 2) if b % 8 in (1, 7))


def raw_word(p, q, width, numerators):
    return sum(((b*p*q//width + b*p//width + b*q//width) % 2) << i
               for i, b in enumerate(numerators))


def affine_rank(words):
    """Rank of the differences to an anchor via most-significant pivots."""
    pivots = {}
    for word in words[1:]:
        v = word ^ words[0]
        while v:
            column = v.bit_length()-1
            if column not in pivots:
                pivots[column] = v
                break
            v ^= pivots[column]
    return len(pivots)


def interpolate(words, labels, dimension, output_bits):
    """Solve all output columns at once by eliminating the augmented affine matrix."""
    columns = dimension+1
    if len(words) != columns or len(labels) != columns:
        raise ValueError('expected a square interpolation system')
    if any(not 0 <= w < 1 << dimension for w in words):
        raise ValueError('word outside its advertised width')
    if any(not 0 <= label < 1 << output_bits for label in labels):
        raise ValueError('label outside its advertised width')
    rows = [w | (1 << dimension) | (label << columns) for w, label in zip(words, labels)]
    xors = 0
    for j in range(columns):
        pivot = next((i for i in range(j, columns) if (rows[i] >> j) & 1), None)
        if pivot is None:
            raise ValueError('singular augmented affine matrix')
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for i in range(columns):
            if i != j and (rows[i] >> j) & 1:
                rows[i] ^= rows[j]
                xors += 1
    checks = []
    for i in range(output_bits):
        check = sum(((row >> (columns+i)) & 1) << j for j, row in enumerate(rows))
        checks.append(check)
    return checks, xors


def evaluate(checks, dimension, word):
    augmented = word | (1 << dimension)
    return sum((bin(check & augmented).count('1') % 2) << j for j, check in enumerate(checks))


def make_panel(width, public):
    numerators = sites(width)
    dimension = len(numerators)
    pairs = []
    for p in range(1, width, 4):
        q = public*pow(p, -1, width) % width
        if p <= q:
            pairs.append((p, q))
    words = [raw_word(p, q, width, numerators) for p, q in pairs]
    rank = affine_rank(words)
    if len(words) != dimension+1 or rank != dimension:
        raise ArithmeticError('admissible raw words failed to form an affine basis')
    # Label 0,1,...,D is the increasing order of the oriented residue pairs.
    checks, xors = interpolate(words, range(len(words)), dimension, dimension.bit_length())
    if words[0] != 0 or any(mask >> dimension for mask in checks):
        raise ArithmeticError('label zero at the zero word must give zero offsets')
    if [evaluate(checks, dimension, w) for w in words] != list(range(len(words))):
        raise ArithmeticError('affine checks failed to reproduce the prescribed labels')
    return pairs, words, checks, xors


def profile(checks, dimension):
    masks = [mask % (1 << dimension) for mask in checks]
    union = 0
    for mask in masks:
        union |= mask
    return union, sum(bin(mask).count('1') for mask in masks)


def census(width):
    dimension = width//8
    unions, terms, xors = [], [], 0
    panels = range(1, width, 8)
    for public in panels:
        _, _, checks, work = make_panel(width, public)
        union, used = profile(checks, dimension)
        unions.append(bin(union).count('1'))
        terms.append(used)
        xors += work
    return dict(width=width, public_panels=len(panels), states_per_panel=dimension+1,
                verified_affine_rank=dimension, raw_word_coordinates=dimension,
                output_parity_checks=dimension.bit_length(),
                lexicographic_labels_union_of_sites_min_max=[min(unions), max(unions)],
                lexicographic_labels_weight_occurrences_min_max=[min(terms), max(terms)],
                setup_modular_inverses=len(panels)*(width//4),
                setup_raw_model_cells=len(panels)*(dimension+1)*dimension,
                interpolation_packed_row_xors=xors)


def measured_control(p, q, width):
    n = p*q
    numerators = sites(width)
    dimension = len(numerators)
    pairs, _, checks, xors = make_panel(width, n % width)
    union, terms = profile(checks, dimension)
    requested = [(j, b) for j, b in enumerate(numerators) if union >> j & 1]
    # Only the public product and interpolation weights enter the acquisition.
    signed = coprime = previous = word = 0
    for j, b in requested:
        endpoint = b*n//width
        for k in range(previous+1, endpoint+1):
            signed += jacobi(k, n)
            coprime += gcd(k, n) == 1
        if signed % 2 != coprime % 2:
            raise ArithmeticError('signed and coprime prefix parities disagree')
        word |= (signed % 2) << j
        previous = endpoint
    label = evaluate(checks, dimension, word)
    sign = 1 if p % 4 == 1 else -1
    expected = tuple(sorted((sign*p % width, sign*q % width)))
    if pairs[label] != expected:
        raise ArithmeticError('measured parity checks gave the wrong oriented label')
    return dict(n=n, prime_factors=[str(p), str(q)], width=width, public_residue=n % width,
                raw_sites_available=dimension, queried_numerators=[b for _, b in requested],
                shared_direct_positions=previous, interpolation_packed_row_xors=xors,
                checks_including_constant_bit=checks, parity_weight_occurrences=terms,
                measured_label=label, oriented_endings=list(pairs[label]))


def study():
    return dict(raw_site_order='increasing odd b below L/2 with b mod 8 in {1,7}',
                label_order='zero-based lexicographic rank of the oriented unordered pair',
                census=[census(width) for width in WIDTHS],
                measured_controls=[measured_control(p, q, width) for p, q, width in
                                   ((3, 11, 16), (5, 13, 32), (11, 139, 128), (53, 181, 128))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = study()
    if args.check:
        if data != json.loads(RECEIPT.read_text()):
            raise SystemExit('positive-grid affine-rank receipt differs')
        print('Verified affine bases and interpolated labels in all 255 panels through width 1024.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
