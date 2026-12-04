"""Compare singleton and consecutive signed binary residue slices on known controls.

Run from the repository root with python3 -m experiments.signed_carry_intervals.
The interval scan receives only N and its stride. The census and carry replay
use known factors to describe the sample and check the algebra independently.
"""

import json
from collections import Counter
from itertools import accumulate, combinations
from math import gcd
from pathlib import Path

from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through, render_certificate, verify_file


def fold(terms, stride):
    """Sum coefficient times 2^position in each residue class."""
    if stride < 1:
        raise ValueError("the stride must be positive")
    slices = [0] * stride
    for exponent, coefficient in terms:
        slices[exponent % stride] += coefficient << exponent
    return slices


def interval_gcds(n, stride):
    """Test one representative per complementary pair, starting with singletons.

    Prefix sums on the doubled cycle give each test in one subtraction and
    one gcd. The whole scan uses stride*(stride-1)/2 gcds.
    """
    if n < 3 or n % 2 == 0:
        raise ValueError("expected an odd integer of at least three")
    slices = fold(signed_digits(n), stride)
    prefix = list(accumulate(slices + slices, initial=0))
    for length in range(1, stride // 2 + 1):
        starts = length if 2 * length == stride else stride
        for start in range(starts):
            total = prefix[start + length] - prefix[start]
            yield start, length, total, gcd(n, total)


def any_singleton_split(n):
    """Above the highest signed bit all nonempty slices are signed powers of two."""
    digits = signed_digits(n)
    for stride in range(2, digits[-1][0] + 1):
        for total in fold(digits, stride):
            if total and 1 < gcd(n, total) < n:
                return True
    return False


def carry_replay(p, q, stride):
    """Divide H-PQ by X-2 over the integers and check the folded identity."""
    p_digits, q_digits = signed_digits(p), signed_digits(q)
    if any(i % stride for i, _ in p_digits):
        raise ValueError("the selected factor is not supported on the stride")
    raw = Counter()
    for i, u in p_digits:
        for j, v in q_digits:
            raw[i + j] += u * v
    target = dict(signed_digits(p * q))
    carry = {}
    previous = 0
    for i in range(max(max(target), max(raw)) + 1):
        current, remainder = divmod(previous + raw[i] - target.get(i, 0), 2)
        if remainder:
            raise ArithmeticError("nonintegral carry")
        if current:
            carry[i] = current
        previous = current
    if previous:
        raise ArithmeticError("carry extends past the top bit")
    endpoints = fold(carry.items(), stride)
    h, companion = fold(target.items(), stride), fold(q_digits, stride)
    for r in range(stride):
        if h[r] != p * companion[r] + 2 * (endpoints[r-1] - endpoints[r]):
            raise ArithmeticError("carry endpoint identity failed")
    return carry, endpoints


def census():
    """Distinct equal-width odd primes through ten bits; grid strides at least four."""
    primes = primes_through(1023)
    grids = {p: gcd(*(i for i, _ in signed_digits(p))) for p in primes}
    counts = Counter()
    for width in range(2, 11):
        cohort = [p for p in primes if p % 2 and p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            counts["prime_pairs"] += 1
            n = p * q
            fixed_hit = next((row for row in interval_gcds(n, 4) if 1 < row[3] < n), None)
            if fixed_hit is None:
                counts["stride_four_no_hit"] += 1
            elif fixed_hit[1] == 1:
                counts["stride_four_singleton"] += 1
            else:
                counts["stride_four_interval_only"] += 1
            for stride in range(4, max(grids[p], grids[q]) + 1):
                if grids[p] % stride and grids[q] % stride:
                    continue
                counts["grid_instances"] += 1
                first = next((row for row in interval_gcds(n, stride) if 1 < row[3] < n), None)
                if first is None:
                    counts["no_hit"] += 1
                elif first[1] == 1:
                    counts["singleton"] += 1
                else:
                    counts["interval_only_at_stride"] += 1
                    if not any_singleton_split(n):
                        counts["interval_only_at_all_strides"] += 1
    return counts


def verify_controls():
    root = Path(__file__).resolve().parents[1]
    fixture = json.loads((root / "benchmarks/signed-carry-intervals.json").read_text())
    for row in fixture:
        n, stride = int(row["n"]), row["stride"]
        tests = list(interval_gcds(n, stride))
        if len(tests) != stride * (stride - 1) // 2:
            raise ArithmeticError("incomplete interval scan")
        if any(g != 1 for _, length, _, g in tests if length == 1) or any_singleton_split(n):
            raise ArithmeticError("a singleton already splits this control")
        for index, (start, length, total, g) in enumerate(tests, 1):
            if 1 < g < n:
                break
        else:
            raise ArithmeticError("the interval scan missed its control")
        pair = sorted((g, n // g))
        if [str(x) for x in pair] != row["factors"] or pair[0] * pair[1] != n:
            raise ArithmeticError("factorization differs from the fixture")
        if (index, start, length) != (row["gcds_to_first_hit"], row["start"], row["length"]):
            raise ArithmeticError("the first successful interval changed")
        carry, endpoints = carry_replay(g, n // g, stride)
        if list(carry.items()) != [tuple(term) for term in row["carry_polynomial"]]:
            raise ArithmeticError("unexpected carry polynomial")
        left, right = endpoints[start-1], endpoints[(start+length-1) % stride]
        if (left - right) % g or total % (n // g) == 0:
            raise ArithmeticError("carry endpoints do not certify the returned factor")
        proof = root / "build/site/proofs" / (row["id"] + ".lean")
        proof.parent.mkdir(parents=True, exist_ok=True)
        proof.write_text(render_certificate(n, pair))
        verify_file(proof)
        print(f"{row['id']}: first split after {index} gcds; endpoints "
              f"{'equal' if left == right else 'congruent but unequal'}; factorization certified.")


if __name__ == "__main__":
    counts = census()
    expected = dict(prime_pairs=4042, stride_four_no_hit=3993, stride_four_singleton=40,
                    stride_four_interval_only=9, grid_instances=262, singleton=92,
                    no_hit=156, interval_only_at_stride=14, interval_only_at_all_strides=10)
    if counts != expected:
        raise ArithmeticError(f"incomplete small census: {counts}")
    print("Census:", dict(counts))
    verify_controls()
