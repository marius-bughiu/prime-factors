"""Predict 32-bit quadratic moment pairs from seven pairs and check exact Bernoulli holdouts."""

import argparse
import json
from math import factorial
from pathlib import Path

from experiments.even_moment_pair_bounds import bernoulli_numbers, native_values
from experiments.regulator_trace_controls import jacobi


MODULUS = 1 << 32
DEGREE = 7
LAST_INDEX = 32
RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "degree-seven-moment-replay.json"


def grid_polynomials(first_root):
    """All monic prefixes of the seven roots, with coefficients in ascending order."""
    rows = [(1,)]
    for index in range(DEGREE):
        root = first_root + 16 * index
        previous = rows[-1]
        product = [0] * (len(previous) + 1)
        for power, coefficient in enumerate(previous):
            product[power] -= root * coefficient
            product[power + 1] += coefficient
        rows.append(tuple(product))
    return rows


def recurrence_coefficients(first_root):
    """Negated lower coefficients of the monic degree-seven polynomial."""
    return tuple(-coefficient for coefficient in grid_polynomials(first_root)[-1][:-1])


def branch_coefficients(plus, minus):
    if len(plus) != DEGREE or len(minus) != DEGREE:
        raise ValueError("Expected two monic degree-seven grids.")
    if any((p - q) % 2 for p, q in zip(plus, minus)):
        raise ValueError("The two grid polynomials must agree modulo two.")
    return (tuple((p + q) // 2 for p, q in zip(plus, minus)),
            tuple((p - q) // 2 for p, q in zip(plus, minus)))


def grid_exponent(r):
    fact = factorial(r)
    return 4 * r + (fact & -fact).bit_length() - 1


def pack_grid(values, first_root, bits):
    """Each coefficient is the monic row applied to the given initial values."""
    if len(values) != DEGREE:
        raise ValueError("Expected seven initial coordinates.")
    word = offset = 0
    for r, row in enumerate(grid_polynomials(first_root)[:-1]):
        zeros = grid_exponent(r)
        coeff = sum(c * x for c, x in zip(row, values)) % (1 << bits)
        if coeff % (1 << zeros):
            raise ValueError("A grid coefficient violates the prescribed divisibility.")
        word |= (coeff >> zeros) << offset
        offset += bits - zeros
    return word, offset


def unpack_grid(word, first_root, bits):
    """Select canonical row coefficients, then solve exactly for integral sample lifts."""
    lifted = []
    for r, row in enumerate(grid_polynomials(first_root)[:-1]):
        zeros = grid_exponent(r)
        width = bits - zeros
        coefficient = (word % (1 << width)) << zeros
        word >>= width
        lifted.append(coefficient - sum(c * x for c, x in zip(row[:-1], lifted)))
    return lifted, word


def pack_seeds(seeds):
    if any((f + g) % 4 or (f - g) % 4 for f, g in seeds):
        raise ValueError("The two signed combinations must be divisible by four.")
    quarter_sums = [(f + g) // 4 for f, g in seeds]
    first, first_width = pack_grid(quarter_sums, 1, 30)
    sums_lifted, _ = unpack_grid(first, 1, 30)
    # B* = B + (A - A0) = F/2 - A0 carries the bit lost by reducing A.
    corrected = [f // 2 - a0 for (f, _), a0 in zip(seeds, sums_lifted)]
    second, second_width = pack_grid(corrected, 9, 31)
    return first | (second << first_width), first_width + second_width


def unpack_seeds(word):
    sums_lifted, remaining = unpack_grid(word, 1, 30)
    corrected, remaining = unpack_grid(remaining, 9, 31)
    if remaining:
        raise ValueError("Packed seed exceeds 235 bits.")
    return [(2 * (a + b) % MODULUS, 2 * (a - b) % MODULUS) for a, b in zip(sums_lifted, corrected)]


def carry_control(seeds, word):
    """Record one seed coordinate where omitting the A−A0 correction flips both high bits."""
    sums_lifted, remaining = unpack_grid(word, 1, 30)
    corrected, _ = unpack_grid(remaining, 9, 31)
    for index, ((f, g), a0, bstar) in enumerate(zip(seeds, sums_lifted, corrected)):
        a, b = (f + g) // 4, (f - g) // 4
        if (a - a0) % (1 << 31) == 1 << 30:
            uncorrected = [2 * (a0 + b) % MODULUS, 2 * (a0 - b) % MODULUS]
            if uncorrected != [f ^ (1 << 31), g ^ (1 << 31)]:
                raise AssertionError("Dropping the carry must change both branch high bits.")
            return {"index": index, "A_mod_2_to_31": a % (1 << 31),
                    "A0_mod_2_to_31": a0 % (1 << 31), "B_mod_2_to_31": b % (1 << 31),
                    "Bstar_mod_2_to_31": bstar % (1 << 31), "uncorrected": uncorrected,
                    "correct": [f, g]}
    raise AssertionError("This selected product must exhibit a nonzero carry.")


def next_pair(window, diagonal, cross):
    """Use integer coefficients before reducing either output to 32 bits."""
    if not (len(window) == len(diagonal) == len(cross) == DEGREE):
        raise ValueError("The recurrence needs seven pairs and seven coefficients per branch.")
    next_four = 0
    next_eight = 0
    for (four, eight), a, b in zip(window, diagonal, cross):
        next_four += a * four + b * eight
        next_eight += b * four + a * eight
    return next_four % MODULUS, next_eight % MODULUS


def signed_residues(window, plus, minus, modulus):
    s = sum(p * (f + g) for (f, g), p in zip(window, plus))
    d = sum(q * (f - g) for (f, g), q in zip(window, minus))
    return s % modulus, d % modulus


def halve_signed(s, d):
    return ((s + d) // 2) % MODULUS, ((s - d) // 2) % MODULUS


def wrapped_control(window, plus, minus, diagonal, cross):
    """One real window and one deliberately perturbed input to the algebraic update."""
    correct = next_pair(window, diagonal, cross)
    old_signed = signed_residues(window, plus, minus, MODULUS)
    naive = halve_signed(*old_signed)
    if naive == correct:
        raise AssertionError("This selected window must expose the wrapped-half error.")

    changed = list(window)
    changed[-1] = tuple((x + MODULUS // 2) % MODULUS for x in changed[-1])
    changed_signed = signed_residues(changed, plus, minus, MODULUS)
    changed_correct = next_pair(changed, diagonal, cross)
    if changed_signed != old_signed or changed_correct != tuple(x ^ (MODULUS // 2) for x in correct):
        raise AssertionError("The paired input perturbation must be hidden by the signed residues.")
    for seed, expected in ((window, correct), (changed, changed_correct)):
        if halve_signed(*signed_residues(seed, plus, minus, 2 * MODULUS)) != expected:
            raise AssertionError("Taking one extra signed bit must recover both branch coordinates.")
    return {
        "signed_residues_32": list(old_signed), "naive_halves": list(naive),
        "canonical_next": list(correct), "perturbed_last_seed": list(changed[-1]),
        "perturbed_next": list(changed_correct),
    }


def study():
    plus, minus = recurrence_coefficients(1), recurrence_coefficients(9)
    diagonal, cross = branch_coefficients(plus, minus)
    orders = list(range(0, 2 * LAST_INDEX + 1, 2))
    bernoulli = bernoulli_numbers(orders[-1] + 1)
    cases = []
    for n in (33, 161):
        tame = [jacobi(a, n) for a in range(n)]
        four, _ = native_values(n, 4, tame, orders, bernoulli)
        eight, _ = native_values(n, 8, tame, orders, bernoulli)
        seeds = [(four[u] % MODULUS, eight[u] % MODULUS) for u in orders[:DEGREE]]
        word, width = pack_seeds(seeds)
        window = unpack_seeds(word)
        if width != 235 or window != seeds:
            raise AssertionError("The 235-bit seed must recover all fourteen residues.")
        checkpoints = []
        for index in range(DEGREE, LAST_INDEX + 1):
            predicted = next_pair(window, diagonal, cross)
            expected = four[2 * index], eight[2 * index]
            if predicted != tuple(value % MODULUS for value in expected):
                raise AssertionError(f"Branch recurrence mismatch at N={n}, index={index}.")
            exact_window = [(four[2*t], eight[2*t]) for t in range(index-DEGREE, index)]
            signed_exact = signed_residues(exact_window, plus, minus, 4 * MODULUS)
            expected_sum, expected_diff = expected[0] + expected[1], expected[0] - expected[1]
            if signed_exact != (expected_sum % (4 * MODULUS), expected_diff % (4 * MODULUS)):
                raise AssertionError("The exact reference failed a signed recurrence modulo 2^34.")
            s, d = signed_residues(window, plus, minus, 2 * MODULUS)
            if halve_signed(s, d) != predicted:
                raise AssertionError("The independent 33-bit signed update disagreed.")
            if index in (DEGREE, 16, LAST_INDEX):
                checkpoints.append({"index": index, "residues": list(predicted)})
            # No subsequent step receives an exact Bernoulli value from the reference.
            window = window[1:] + [predicted]
        case = {"n": n, "packed_seed_hex": f"{word:059x}", "checkpoints": checkpoints}
        if n == 161:
            case["seed_carry_control"] = carry_control(seeds, word)
            case["wrapped_half_control"] = wrapped_control(seeds, plus, minus, diagonal, cross)
        cases.append(case)
    return {
        "modulus": MODULUS, "seed_pairs_per_product": DEGREE,
        "uncompressed_seed_bits_per_product": 2 * 32 * DEGREE, "packed_seed_bits_per_product": width,
        "last_index": LAST_INDEX, "checked_signed_precision_bits": 34, "checked_holdout_components": 2 * len(cases) * (LAST_INDEX + 1 - DEGREE),
        "diagonal_coefficients": list(diagonal), "cross_coefficients": list(cross), "cases": cases,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    report = study()
    if args.check:
        if report != json.loads(RECEIPT.read_text()):
            raise SystemExit("The exact degree-seven replay differs from its receipt.")
        print(f"Checked {report['checked_holdout_components']} held-out residues from 235-bit seeds, including carry and wrapped-halving controls.")
    else:
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
