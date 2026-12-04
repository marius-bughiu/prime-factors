"""Reproduce the truncated binary carry measurements for the synthetic controls."""

from itertools import combinations
from math import comb, isqrt
from pathlib import Path


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks' / 'sparse-complement-positions.json'


def positions(low, width, terms):
    """Possible nonzero complement bit positions, excluding the fixed low bit."""
    ones = [i for i in range(width) if (low >> i) & 1]
    deficit = terms - len(ones)
    if deficit < 0:
        return None
    pool = set(range(max(1, width - deficit + 1), width - 1))
    for bit in ones:
        pool.update(range(max(1, bit - deficit), min(width - 1, bit + 1)))
    return sorted(pool)


def splits_at_sum(n, total):
    discriminant = total*total - 4*n
    if total <= 0 or discriminant < 0:
        return False
    gap = isqrt(discriminant)
    return gap*gap == discriminant and (total-gap) % 2 == 0 and total-gap > 2


def measure(n):
    """Read the public product; try complement weights one through four on both sides."""
    if n <= 1 or n % 2 == 0:
        raise ValueError("Expected an odd product greater than one")
    width = (n.bit_length() + 1) // 2
    radix = 1 << width
    low = n % radix
    modulus = (n-1) & -(n-1)
    lower = isqrt(4*n-1) + 1
    first_sum = lower + (-n-1-lower) % (modulus*modulus)
    low_sum = 2*radix - 1 - low
    result = dict(width=width, low_weight=bin(low).count("1"), interior_by_weight=[],
                  capacities_by_weight=[], trials_by_weight=[], trials=0, factor=None,
                  cofactor=None, common_modulus=modulus, common_first_split=splits_at_sum(n, first_sum),
                  low_sum_split=splits_at_sum(n, low_sum), common_earlier_lifts=None, fermat_steps=None)
    for weight in range(1, 5):
        pool = positions(low, width, 4*weight)
        capacity = 0 if pool is None else comb(len(pool), weight - 1)
        result["interior_by_weight"].append(len(pool or []))
        result["capacities_by_weight"].append(capacity)
        trials = 0
        if capacity and result["factor"] is None:
            for choice in combinations(pool, weight-1):
                trials += 1
                factor = radix - 1 - sum(1 << i for i in choice)
                if factor <= 1:
                    continue
                cofactor, remainder = divmod(n, factor)
                if remainder or cofactor.bit_length() != width or bin(radix-cofactor).count("1") > 4:
                    continue
                result.update(factor=factor, cofactor=cofactor)
                true_sum = factor + cofactor
                lifts, rem = divmod(true_sum-first_sum, modulus*modulus)
                if rem == 0 and lifts >= 0:
                    result["common_earlier_lifts"] = lifts
                result["fermat_steps"] = true_sum//2 - isqrt(n-1)
                if n.bit_length() <= 32:
                    first = isqrt(n-1) + 1
                    result["fermat_steps"] = next(
                        i for i in range(1, result["fermat_steps"] + 1)
                        if splits_at_sum(n, 2*(first+i-1))
                    )
                break
        result["trials_by_weight"].append(trials)
        result["trials"] += trials
    return result
