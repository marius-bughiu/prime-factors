"""Recover factor-sum residues from six low digits of quadratic readings on small products."""

import argparse
import json
from collections import Counter, defaultdict
from math import comb
from pathlib import Path

from experiments.degree_seven_moment_replay import grid_exponent, grid_polynomials
from experiments.even_moment_pair_bounds import bernoulli_numbers, native_values
from experiments.regulator_trace_controls import jacobi


RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "prime-grid-signature.json"
MASKS = ((1, 4, 32), (1, 4, 56), (1, 32, 24), (1, 6, 40),
         (1, 4, 40), (1, 4, 48), (1, 6, 48), (1, 32, 6))
EXAMPLES = ((3, 11), (5, 109), (5, 181), (13, 109), (3, 67), (31, 223))


def residue_signature(p, q):
    """Compute the fourteen low digits from local factor classes for a separate reference."""
    signature = 0
    for degree, width in enumerate((8, 16, 32, 32, 64, 64, 64)):
        x, y = p % width, q % width
        for branch, offset in enumerate((1, 9)):
            terms = []
            for b in range(1, width // 2, 2):
                square = (b * x * y) ** 2
                if square % 16 == offset and comb(square % 128 // 16, degree) % 2:
                    terms.append(b*x*y // width + b*x // width + b*y // width)
            signature |= (sum(terms) % 2) << (2*degree + branch)
    return signature


def plus_six(signature):
    return sum((signature >> (2*r) & 1) << r for r in range(6))


def label(n, six):
    return sum((bin(six & mask).count('1') % 2) << i
               for i, mask in enumerate(MASKS[(n % 64) // 8]))


def residue_panels():
    panels = {}
    all_differences = set()
    for product_residue in range(1, 64, 8):
        classes = defaultdict(list)
        labels = {}
        for p in range(1, 64, 2):
            q = product_residue * pow(p, -1, 64) % 64
            if p > q:
                continue
            signature = residue_signature(p, q)
            classes[signature].append([p, q])
            measured = label(product_residue, plus_six(signature))
            if measured in labels and labels[measured] != signature:
                raise AssertionError("Three selected tests merged two different signatures.")
            labels[measured] = signature
        assert set(labels) == set(range(8)) and len(classes) == 8
        assert Counter(map(len, classes.values())) == {2: 7, 4: 1}
        for pairs in classes.values():
            if len(pairs) == 4:
                assert all(p == q for p, q in pairs)
            else:
                (p, q), other = pairs
                assert other == [64-q, 64-p]
        words = {plus_six(s) for s in classes}
        all_differences.update(u ^ v for u in words for v in words if u != v)
        panels[product_residue] = [
            dict(signature=labels[k], pairs=classes[labels[k]]) for k in range(8)
        ]
    assert all_differences == set(range(1, 64))
    return panels


def reference(n, last_order=12):
    orders = tuple(range(0, last_order+1, 2))
    bernoulli = bernoulli_numbers(last_order+1)
    tame = [jacobi(j, n) for j in range(n)]
    four, _ = native_values(n, 4, tame, orders, bernoulli)
    eight, _ = native_values(n, 8, tame, orders, bernoulli)
    return [(four[m], eight[m]) for m in orders]


def measured_bits(sums):
    """The measurement uses six public residues at precision 26 and no factor input."""
    if len(sums) != 6:
        raise ValueError("Six signed sums are required.")
    six = 0
    for r, row in enumerate(grid_polynomials(1)[:6]):
        residue = sum(c*x for c, x in zip(row, sums)) % (1 << 26)
        scale = 1 << (grid_exponent(r) + 2)
        quotient, remainder = divmod(residue, scale)
        if remainder:
            raise ValueError("The readings violate the grid divisibility.")
        six |= (quotient % 2) << r
    return six


def recover(n, sums, panels):
    six = measured_bits(sums)
    key = label(n, six)
    pairs = panels[n % 64][key]['pairs']
    a = min(p for p, _ in pairs)
    residue = ((a*a + n) * pow(a, -1, 512)) % 512
    return dict(plus_bits=six, label=key, anchor=a, factor_pairs_mod64=pairs,
                sum_candidates_mod512=sorted({residue, -residue % 512}))


def study():
    panels = residue_panels()
    controls = []
    for p, q in EXAMPLES:
        n = p*q
        pairs = reference(n)
        sums = [(f+g) % (1 << 26) for f, g in pairs[:6]]
        result = recover(n, sums, panels)
        observed = 0
        for branch, offset in enumerate((1, 9)):
            values = [f+g if branch == 0 else f-g for f, g in pairs]
            for r, row in enumerate(grid_polynomials(offset)[:7]):
                coefficient = sum(c*x for c, x in zip(row, values))
                quotient, remainder = divmod(coefficient, 1 << (grid_exponent(r)+2))
                assert remainder == 0
                observed |= (quotient % 2) << (2*r+branch)
        assert observed == residue_signature(p, q) == panels[n % 64][result['label']]['signature']
        assert sorted((p % 64, q % 64)) in result['factor_pairs_mod64']
        assert (p+q) % 512 in result['sum_candidates_mod512']
        controls.append(dict(n=n, factors=[p,q], measured_signed_sums=sums, signature=observed,
                             true_sum_mod512=(p+q) % 512, **result))
    higher = []
    for p, q in ((31, 223), (127, 191)):
        n = p*q
        sums = [f+g for f, g in reference(n, last_order=14)]
        numerator = sum(c*x for c, x in zip(grid_polynomials(1)[7], sums)) % (1 << 35)
        bit, remainder = divmod(numerator, 1 << 34)
        assert remainder == 0 and p % 64 == q % 64
        higher.append(dict(n=n, factors=[str(p), str(q)], signed_residue_35=numerator,
                           degree_seven_bit=bit, true_sum_mod4096=(p+q) % 4096))
    assert [row['degree_seven_bit'] for row in higher] == [1, 0]
    return dict(precision=26, maximum_half_order=5, residue_panels=panels,
                attainable_nonzero_differences_of_six_bits=63, examples=controls, degree_seven=higher)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = study()
    if args.check:
        if json.loads(json.dumps(data)) != json.loads(RECEIPT.read_text()):
            raise SystemExit("Prime grid signature receipt differs.")
        print("Verified eight residue panels and six independent Bernoulli-to-sum controls.")
    else:
        print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
