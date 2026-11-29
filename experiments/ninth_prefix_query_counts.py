"""Find the smallest fixed menu attaining the first-ninth cutoff at three bounded widths."""

import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/ninth-prefix-query-counts.json'


def differences(width):
    last = width//9+1
    masks = set()
    for n in range(1, width, 8):
        observations = set()
        for p in range(1, width, 2):
            q = n*pow(p, -1, width)%width
            if p > q:
                continue
            total = p+q
            total = (total if total%8 == 2 else -total)%32
            bits = sum(((j*p*q//width+j*p//width+j*q//width)%2) << (j-1)
                       for j in range(1, last+1))
            observations.add((bits, total))
        masks.update(a^b for (a,s), (b,t) in combinations(observations, 2) if s != t)
    return masks


def minimum_menu(masks):
    # Hitting a smaller difference also hits every difference containing it.
    minimal = []
    for mask in sorted(masks, key=lambda m: (bin(m).count('1'), m)):
        if not any(small & mask == small for small in minimal):
            minimal.append(mask)
    if 0 in minimal:
        raise ValueError('the complete menu cannot resolve all sums')

    @lru_cache(None)
    def choose(remaining, budget):
        if not remaining:
            return ()
        if not budget:
            return None
        # Pairwise disjoint differences require different selected endpoints.
        used = required = 0
        for diff in remaining:
            if not used & diff:
                used |= diff
                required += 1
        if required > budget:
            return None
        # Every solution must hit at least one position of this difference.
        candidates = []
        first = remaining[0]
        while first:
            bit = first & -first
            first -= bit
            rest = tuple(diff for diff in remaining if not diff & bit)
            candidates.append((len(rest), bit, rest))
        for _, bit, rest in sorted(candidates):
            suffix = choose(rest, budget-1)
            if suffix is not None:
                return (bit.bit_length(),) + suffix
        return None

    pending = tuple(minimal)
    for k in range(max((mask.bit_length() for mask in pending), default=0)+1):
        result = choose(pending, k)
        if result is not None:
            return sorted(result)
    raise ArithmeticError('no hitting set despite distinct complete observations')


def study():
    rows = []
    for width in (64, 128, 256):
        constraints = differences(width)
        sites = minimum_menu(constraints)
        mask = sum(1 << (j-1) for j in sites)
        if not all(mask & diff for diff in constraints):
            raise ArithmeticError('proposed menu misses a distinct signed sum')
        rows.append(dict(width=width, last=width//9+1, distinct_differences=len(constraints),
                         minimum_readings=len(sites), example_numerators=sites))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = study()
    if args.check:
        if data != json.loads(FIXTURE.read_text()):
            raise SystemExit('first-ninth menu count changed')
        print('Verified minimum fixed menu sizes at widths 64, 128 and 256.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
