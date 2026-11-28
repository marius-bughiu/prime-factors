"""Complete classroom census for the public 3:2 endpoint formula and seven adjacent labels."""

import argparse
import json
from bisect import bisect_left, bisect_right
from math import isqrt
from typing import NamedTuple, Optional, Tuple

from scripts.factor import primes_through


U = 2**17
SCALE = 4096
LOWER = 6080  # 4096 * (3/2 - 1/64)
ENDPOINT = SCALE * U**2
FIRST_N = (ENDPOINT + LOWER) // (LOWER + 1)
LAST_N = (ENDPOINT - 1) // LOWER
OFFSETS = tuple(range(8))
CLASSROOM_N = 11572127519


class Reading(NamedTuple):
    label: int
    discriminant: int
    square_root: Optional[int]
    factors: Optional[Tuple[int, int]]


def in_window(n):
    return LOWER * n < ENDPOINT <= (LOWER + 1) * n


def read_label(n, z):
    discriminant = z*z - 24*n
    if discriminant < 0:
        return Reading(z, discriminant, None, None)
    root = isqrt(discriminant)
    if root*root != discriminant:
        return Reading(z, discriminant, None, None)
    p, rem_p = divmod(z + root, 6)
    q, rem_q = divmod(z - root, 4)
    factors = (p, q) if rem_p == rem_q == 0 and 1 < p < q and p*q == n else None
    return Reading(z, discriminant, root, factors)


def readings(n):
    """Use only the product and the fixed classroom constants."""
    if not in_window(n):
        return []
    first_label = 2*U + 3*n//U + 1
    return [read_label(n, first_label + offset) for offset in OFFSETS]


def products_and_count(primes):
    """Count all eligible pairs. Enumerate the public-window subset in (p,q) order."""
    eligible = 0
    pairs = []
    for i, p in enumerate(primes):
        first_full = (U**2//2 + p - 1)//p
        eligible += len(primes) - bisect_left(primes, first_full, i+1)
        start = bisect_left(primes, (FIRST_N+p-1)//p, i+1)
        stop = bisect_right(primes, LAST_N//p, start)
        pairs.extend((p, q) for q in primes[start:stop])
    return pairs, eligible


def products_by_multiples(primes):
    """Independent window enumeration, by marking every multiple of each possible p."""
    prime_set = set(primes)
    products = set()
    for p in primes:
        first = FIRST_N + (-FIRST_N) % p
        for n in range(first, LAST_N+1, p):
            q = n//p
            if p < q and q in prime_set:
                products.add(n)
    return products


def census():
    primes = [p for p in primes_through(U-1) if p >= U//2]
    pairs, eligible = products_and_count(primes)
    products = {p*q for p, q in pairs}
    if len(products) != len(pairs) or products != products_by_multiples(primes):
        raise ArithmeticError("Bisection and the multiple scan disagree on the window population")

    hits = [0]*len(OFFSETS)
    squares = [0]*len(OFFSETS)
    roots = [0]*len(OFFSETS)
    baseline_pairs = []
    band_pairs = 0
    for index, (p, q) in enumerate(pairs, 1):
        n = p*q
        observations = readings(n)
        if len(observations) != len(OFFSETS):
            raise ArithmeticError("A census pair failed the public product test")
        # Prime coordinates are evaluation data. The reader above received only n.
        in_band = 32*abs(2*q-3*p) <= p
        band_pairs += in_band
        for j, row in enumerate(observations):
            squares[j] += row.square_root is not None
            roots[j] += row.discriminant >= 0
            expected = (p, q) if row.label == 3*p+2*q else None
            if row.factors != expected:
                raise ArithmeticError("Recovered factors disagree with the true weighted sum")
            if row.factors is None:
                continue
            hits[j] += 1
            if j == 0:
                baseline_pairs.append(dict(
                    window_index=index, n=str(n), factors=[str(x) for x in row.factors],
                    label=row.label, root=row.square_root, direct_band=in_band,
                    raw_rank=row.label-isqrt(24*n-1)))
        if in_band and observations[0].factors is None:
            raise ArithmeticError("The endpoint formula lost a direct-band pair")

    # A pair's genuine sum equals at most one label. Subtract later visits saved
    # by a verified early split. Every visited discriminant here is nonnegative.
    if roots != [len(pairs)]*len(OFFSETS):
        raise ArithmeticError("First-hit square-root accounting requires nonnegative discriminants")
    menus = []
    for size in (1, 2, 4, 8):
        full = sum(roots[:size])
        saved = sum((size-j-1)*hits[j] for j in range(size))
        menus.append(dict(labels=size, splits=sum(hits[:size]), all_square_roots=full,
                          first_split_square_roots=full-saved))
    return dict(prime_interval=[U//2, U-1], primes=len(primes), eligible_pairs=eligible,
                product_window=[FIRST_N, LAST_N], window_pairs=len(pairs), direct_band_pairs=band_pairs,
                baseline_splits=baseline_pairs, offsets=list(OFFSETS), squares_by_offset=squares,
                splits_by_offset=hits, menus=menus)


def check(result):
    """Freeze the finite counts and the original independently published classroom control."""
    if (result["primes"], result["eligible_pairs"], result["window_pairs"],
            result["direct_band_pairs"], len(result["baseline_splits"])) != (5709, 9833320, 2802, 1, 5):
        raise ArithmeticError("Population or baseline count changed")
    control = readings(CLASSROOM_N)[0]
    if control != Reading(527009, 7425625, 2725, (88289, 131071)):
        raise ArithmeticError("The original classroom control changed")
    if result["splits_by_offset"] != [5, 6, 0, 1, 2, 0, 9, 4]:
        raise ArithmeticError("Nearby label counts changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the frozen population and the original worked example")
    parser.add_argument("--json", action="store_true", help="print the complete counts and all five baseline splits")
    args = parser.parse_args()
    result = census()
    if args.check:
        check(result)
    if args.json or not args.check:
        print(json.dumps(result, indent=2))
    else:
        print("Verified 2,802 window products and five endpoint splits among 9,833,320 eligible pairs.")


if __name__ == "__main__":
    main()
