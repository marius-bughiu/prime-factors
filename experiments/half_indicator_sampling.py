"""Exact minimum sample sizes for binary half-interval readings on small dyadic groups."""

import argparse
import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'half-indicator-sampling.json'
SIZES = (1, 2, 4, 8, 16, 32)


def product_words(m):
    """List one full M-bit pair reading per distinct orbit in each product fiber."""
    modulus = 8 * m
    profile = [pow(5, i, modulus) // (4 * m) for i in range(2 * m)]
    fibers = []
    for s in range(m):
        words = {sum((profile[(j + i) % (2*m)] ^ profile[(j + s - i) % (2*m)]) << j
                     for j in range(m)) for i in range(m)}
        fibers.append(sorted(words))
    return fibers


def differences(fibers):
    return sorted({a ^ b for fiber in fibers for a, b in combinations(fiber, 2)})


def minimum_sample(m, fibers, universal):
    """Hit every unequal-word difference. For universal sets rotate a longest gap to the end."""
    clauses = differences(fibers)
    live = (1 << len(clauses)) - 1
    misses = [sum(1 << i for i, clause in enumerate(clauses) if not clause & (1 << j))
              for j in range(m)]
    lower = (max(map(len, fibers)) - 1).bit_length()
    attempts = []

    for k in range(lower, m + 1):
        count = 0

        def works(indices):
            nonlocal count
            count += 1
            uncovered = live
            for j in indices:
                uncovered &= misses[j]
            return uncovered == 0

        def gap_sets(prefix, need, endpoint, gap):
            if not need:
                yield prefix + (endpoint,)
                return
            last = prefix[-1]
            start = max(last + 1, endpoint - need * gap)
            stop = min(last + gap, endpoint - need)
            for j in range(start, stop + 1):
                yield from gap_sets(prefix + (j,), need - 1, endpoint, gap)

        if universal and k >= 2:
            candidates = (indices for gap in range((m+k-1)//k, m-k+2)
                          for indices in gap_sets((0,), k-2, m-gap, gap))
        else:
            candidates = combinations(range(m), k)
        for indices in candidates:
            if works(indices):
                attempts.append(count)
                return dict(minimum=k, exponents=list(indices), information_lower_bound=lower,
                            samples_tested_by_size=attempts)
        attempts.append(count)
    raise AssertionError('Even all columns failed to separate a known distinct word.')


def linear_value(word, weights):
    return sum(weight for j, weight in enumerate(weights) if word & (1 << j))


def integer_weights(m, fibers):
    """At the last differing bit, each comparison excludes at most one integer weight."""
    ending = [[] for _ in range(m)]
    for fiber in fibers:
        for lo, hi in combinations(fiber, 2):
            ending[(hi ^ lo).bit_length()-1].append((lo, hi))
    weights = []
    for comparisons in ending:
        # The upper word has a one at its highest differing coordinate.
        blocked = {linear_value(lo, weights) - linear_value(hi, weights) for lo, hi in comparisons}
        weight = 0
        while weight in blocked:
            weight += 1
        weights.append(weight)
    return weights, sum(map(len, ending))


def replay(m):
    modulus = 8*m
    fibers = product_words(m)
    uniform = minimum_sample(m, fibers, True)
    adapted = [minimum_sample(m, [fiber], False) for fiber in fibers[:2]]
    weights, comparisons = integer_weights(m, fibers)
    mask = sum(1 << j for j in uniform['exponents'])
    # Independent direct arithmetic on every original unordered odd residue pair.
    numerators = [pow(5, j, modulus) for j in range(m)]
    words = {a: sum(((j * a // (4*m)) & 1) << i for i, j in enumerate(numerators))
             for a in range(1, modulus, 2)}
    samples, scalars = {}, {}
    for a, b in combinations_with_replacement(words, 2):
        word = words[a] ^ words[b]
        target = min(tuple(sorted((a * r % modulus, b * r % modulus)))
                     for r in (1, 4*m-1, 4*m+1, modulus-1))
        for table, value in ((samples, word & mask), (scalars, linear_value(word, weights))):
            assert table.setdefault((a*b % modulus, value), target) == target
    assert len(samples) == len(scalars) == 2*m*(m+1)
    assert sum(weights) <= comparisons
    return dict(modulus=modulus, independent_raw_coordinates=m, uniform=uniform,
                adapted_even_exponent=adapted[0], adapted_odd_exponent=adapted[-1],
                inequalities=comparisons, integer_weights=weights, total_weight=sum(weights),
                weighted_raw_coordinates=sum(w != 0 for w in weights),
                joint_classes=len(samples), original_unordered_pairs=2*m*(4*m+1))


def study():
    return [replay(m) for m in SIZES]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('The half-indicator sampling receipt differs')
        print('Verified minimum sample sizes, integer weights, and complete product fibers.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
