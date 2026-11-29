"""Check square removal on every chosen radicand and the first sixteen powers."""

from collections import Counter
import json
from math import isqrt
from pathlib import Path


def period_length(d):
    """Length of the periodic part of the continued fraction of sqrt(d)."""
    root = isqrt(d)
    numerator, denominator, coefficient = 0, 1, root
    length = 0
    while True:
        numerator = denominator * coefficient - numerator
        denominator = (d - numerator * numerator) // denominator
        coefficient = (root + numerator) // denominator
        length += 1
        if coefficient == 2 * root:
            return length


def census():
    counts = Counter()
    root_counts = Counter()
    for d in range(2, 34):
        if d % 4 not in (1, 2):
            continue
        if isqrt(d) ** 2 == d:
            counts["squares excluded"] += 1
            continue
        counts[f"radicands {d % 4} mod 4"] += 1
        for y in range(1, 2049):
            x = isqrt(1 + d * y * y)
            if x * x == 1 + d * y * y:
                break
        else:
            raise AssertionError(f"No positive unit within the fixed bound for {d}")
        negative = period_length(d) % 2 == 1
        counts["negative solvable" if negative else "negative insoluble"] += 1
        powers = [(1, 0)]
        for exponent in range(1, 17):
            u, v = powers[-1]
            u, v = x * u + d * y * v, x * v + y * u
            assert u * u - d * v * v == 1
            powers.append((u, v))
            original = u
            roots = 0
            while u % (2 * d) == 1:
                previous = u
                u = isqrt((u + 1) // 2)
                assert 2 * u * u == previous + 1
                roots += 1
            power_of_two = exponent & -exponent
            assert (1 << roots) == power_of_two
            assert u == powers[exponent // power_of_two][0]
            assert (u % (2 * d) == 2 * d - 1) == negative
            assert original >= 2 ** (2 ** roots)
            root_counts[roots] += 1
    return dict(sorted(counts.items())), dict(sorted(root_counts.items()))


if __name__ == "__main__":
    counts, roots = census()
    actual = {"radicands": counts, "square_roots": {str(k): v for k, v in roots.items()}}
    receipt = Path(__file__).resolve().parents[1] / 'benchmarks' / 'pell-unit-odd-part.json'
    if actual != json.loads(receipt.read_text()):
        raise SystemExit("Pell unit census differs from the reviewed counts")
    print(json.dumps(actual, sort_keys=True))
