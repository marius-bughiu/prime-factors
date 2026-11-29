"""Exhaust all unordered pairs and half-interval readings at small binary moduli."""

import json
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'half-indicator-kernel.json'


def binary_rank(columns):
    pivots = {}
    for column in columns:
        while column:
            pivot = column.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = column
                break
            column ^= pivots[pivot]
    return len(pivots)


def census(modulus):
    half = modulus // 2
    odds = range(1, modulus, 2)
    words = {a: sum(((j * a // half) & 1) << i for i, j in enumerate(odds)) for a in odds}
    pairs, lower, with_product = Counter(), set(), Counter()
    for a, b in combinations_with_replacement(odds, 2):
        word = words[a] ^ words[b]
        pairs[word] += 1
        if b < half:
            lower.add(word)
        with_product[(a * b % modulus, word)] += 1
    return {
        'modulus': modulus, 'rank': binary_rank(words.values()), 'pair_vectors': len(pairs),
        'lower_pair_vectors': len(lower), 'with_product': len(with_product),
        'joint_orbit_sizes': {str(k): v for k, v in sorted(Counter(with_product.values()).items())},
    }


def main():
    expected = json.loads(RECEIPT.read_text())
    observed = [census(row['modulus']) for row in expected]
    if observed != expected:
        raise SystemExit('Half-indicator rank, pair count or orbit size differs from the receipt')
    print(f"Checked all unordered pairs at {len(observed)} moduli through {observed[-1]['modulus']}.")


if __name__ == '__main__':
    main()
