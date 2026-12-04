"""Check supplied gap shapes on all eligible prime pairs of widths 8 through 12.

Run with python3 -m experiments.normalized_gap_shape_census.
"""

from collections import Counter
from itertools import combinations
from math import comb, isqrt

from experiments.cyclic_complement_census import bits
from experiments.cyclic_complement_positions import cyclic_mask
from scripts.factor import primes_through


def valuation(value):
    return (value & -value).bit_length() - 1


def scale_case(p, q, modulus):
    """Verify recovery using the actual odd shapes obtained from these known primes."""
    n = p*q
    x, y = modulus-p, modulus-q
    if not x or not y:
        if n % modulus:
            raise ValueError(f"{n} has inconsistent zero gap")
        return "zero gap"
    i, j = valuation(x), valuation(y)
    a, b = x >> i, y >> j
    public = valuation(n-1)
    if i != j:
        shape_at_lower_scale = a if i < j else b
        recovered = modulus - (shape_at_lower_scale << public)
        if public != min(i, j) or recovered not in (p, q):
            raise ValueError(f"{n} failed the unequal-scale valuation formula")
        return "unequal"

    discriminant = modulus**2*(a-b)**2 + 4*a*b*n
    root = isqrt(discriminant)
    scale, rem = divmod(modulus*(a+b)-root, 2*a*b)
    if root**2 != discriminant or rem or scale != (1 << i) or i >= public:
        raise ValueError(f"{n} failed the common-scale quadratic formula")
    if (modulus-scale*a, modulus-scale*b) != (p, q):
        raise ValueError(f"{n} failed to reconstruct both primes")
    return "equal"


def shape_menu(width, support, weight):
    # A stripped gap starts at bit one or higher and ends at bit width-2 or lower.
    # After shifting its first bit to zero, its last possible offset is width-3.
    return {tail for tail in combinations(range(1, width-2), weight-1)
            if any(all((start+d) % width in support for d in tail) for start in support)}


def check_menus(p, q, width):
    modulus = (1 << width)-1
    left, right = bits(modulus-p), bits(modulus-q)
    terms = len(left)*len(right)
    residue = (p*q) % modulus
    mask = cyclic_mask(residue, width, terms)
    if mask is None:
        raise ValueError(f"{p*q} excluded at the true weights")
    support = set(bits(mask))
    menus = {k: shape_menu(width, support, k) for k in {len(left), len(right)}}
    complete = []
    for positions in (left, right):
        tail = tuple(i-positions[0] for i in positions[1:])
        menu = menus[len(positions)]
        if tail not in menu:
            raise ValueError(f"{p*q} lost a true normalized shape")
        complete.append(len(menu) == comb(width-3, len(positions)-1))
    return terms-len(bits(residue)), complete


def main():
    primes = primes_through(4095)
    totals, by_slack = Counter(), Counter()
    print("Width   Unequal   Equal   Zero gap")
    for width in range(8, 13):
        radix = 1 << width
        candidates = [p for p in primes if p.bit_length() == width and len(bits(radix-p)) <= 4]
        counts = Counter()
        for p, q in combinations(candidates, 2):
            if (p*q).bit_length() != 2*width:
                continue
            case = scale_case(p, q, radix-1)
            counts[case] += 1
            if case == "zero gap":
                continue
            slack, (p_full, q_full) = check_menus(p, q, width)
            group = "positive" if slack > 0 else "zero"
            by_slack[group, "pairs"] += 1
            by_slack[group, "p"] += p_full
            by_slack[group, "q"] += q_full
            by_slack[group, "both"] += p_full and q_full
        totals.update(counts)
        print(f"{width:5}   {counts['unequal']:7}   {counts['equal']:5}   {counts['zero gap']:8}")
    if (totals["unequal"], totals["equal"], totals["zero gap"]) != (1775, 444, 0):
        raise ValueError(f"Unexpected scale counts {totals}")
    print(f"  All   {totals['unequal']:7}   {totals['equal']:5}   {totals['zero gap']:8}")
    print("True slack   Pairs   All shapes for p   All shapes for q   Both menus full")
    for group, expected in (("zero", (861, 267, 618, 119)), ("positive", (1358, 1356, 1358, 1356))):
        row = tuple(by_slack[group, field] for field in ("pairs", "p", "q", "both"))
        if row != expected:
            raise ValueError(f"Unexpected {group}-slack counts {row}")
        pairs, p_full, q_full, both = row
        print(f"{group:>10}   {pairs:5}   {p_full:16}   {q_full:16}   {both:15}")


if __name__ == "__main__":
    main()
