"""Count ambiguous odd-prime residue rows for a supplied initial prefix window.

Run e.g. python3 experiments/odd_prefix_collision_population.py 37 1009 2017 --fraction 5
No Jacobi values of a prime product are evaluated. Every row is counted at each
listed width, with equal weight for each ordered pair of nonzero residues.
"""

import argparse
import json
from math import isqrt


def validate(width, fraction):
    if not 3 <= width <= 4093 or width % 2 == 0:
        raise ValueError("the width must be an odd prime between 3 and 4093")
    if any(width % p == 0 for p in range(3, isqrt(width) + 1, 2)):
        raise ValueError("the width must be prime")
    if fraction < 2:
        raise ValueError("the reciprocal scan fraction must be at least two")


def census(width, fraction):
    validate(width, fraction)
    half = width // 2
    sites = width // fraction
    columns = [0] * width
    inverses = [0] * width
    for ending in range(1, width):
        inverses[ending] = pow(ending, -1, width)
        value = 0
        for site in range(1, half + 1):
            value = (value << 1) | ((site * ending % width) % 2)
        columns[ending] = value

    ambiguous = flat_ambiguous = public_ambiguous = max_classes = energy = 0
    longest = None
    all_ones = (1 << half) - 1
    prefix_ones = (1 << sites) - 1
    total = 0
    for product in range(1, width):
        fibers = {}
        nonconstant = []
        for a in range(1, half + 1):
            b = product * inverses[a] % width
            # One representative per swap and simultaneous sign orbit.
            if a > min(b, width - b):
                continue
            multiplicity = 2 if b in (a, width - a) else 4
            word = columns[a] ^ columns[b]
            prefix = word >> (half - sites)
            classes, endings = fibers.get(prefix, (0, 0))
            fibers[prefix] = (classes + 1, endings + multiplicity)
            if word not in (0, all_ones):
                nonconstant.append(word)

        product_ambiguous = False
        for prefix, (classes, endings) in fibers.items():
            total += endings
            energy += endings * endings
            max_classes = max(max_classes, classes)
            if classes > 1:
                product_ambiguous = True
                ambiguous += endings
                if prefix in (0, prefix_ones):
                    flat_ambiguous += endings
        public_ambiguous += product_ambiguous

        # The longest common prefix is attained by neighboring binary words
        # in sorted order. The first observed site is the most significant bit.
        nonconstant.sort()
        for left, right in zip(nonconstant, nonconstant[1:]):
            if left == right:
                raise ArithmeticError("distinct orbits have identical full words")
            common = half - (left ^ right).bit_length()
            longest = common if longest is None else max(longest, common)

    if total != (width - 1) ** 2:
        raise ArithmeticError("the orbit sizes failed to cover the ordered pairs")
    return {
        "width": width,
        "fraction_denominator": fraction,
        "sites": sites,
        "ordered_rows": total,
        "ambiguous_ordered_rows": ambiguous,
        "ambiguous_rows_on_constant_prefixes": flat_ambiguous,
        "public_products_with_ambiguity": public_ambiguous,
        "max_unsigned_classes_in_a_fiber": max_classes,
        "ordered_collision_energy": energy,
        "longest_nonconstant_common_prefix": longest,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="+", type=int)
    parser.add_argument("--fraction", type=int, default=5)
    args = parser.parse_args()
    try:
        results = [census(width, args.fraction) for width in args.widths]
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
