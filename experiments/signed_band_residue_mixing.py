"""Exact coloring histograms for the fixed-word residue mixing theorem.

Run with python3 -m experiments.signed_band_residue_mixing. The larger words
are synthetic 2,048-bit integers chosen by digit pattern, without any condition
on their factorization. Only modular square-test multiplicities are computed.
"""

from itertools import product
from math import gcd

from experiments.signed_trinomial_factors import signed_digits


def histogram(word, modulus):
    """Count all ordered ternary colorings, including empty groups."""
    grid = [[0] * modulus for _ in range(modulus)]
    grid[0][0] = 1
    for bit in word:
        digit = bit % modulus
        grid = [
            [cell + grid[(s - digit) % modulus][t] + row[(t - digit) % modulus]
             for t, cell in enumerate(row)]
            for s, row in enumerate(grid)
        ]
    return grid


def counts(n, word, modulus):
    grid = histogram(word, modulus)
    squares = {i * i % modulus for i in range(modulus)}
    surviving = sum(
        cell for s, row in enumerate(grid) for t, cell in enumerate(row)
        if ((n - s - t) ** 2 - 4 * s * t) % modulus in squares
    )
    total = sum(map(sum, grid))
    assert total == 3 ** len(word)
    return surviving, total


def small_controls():
    for n in (71, 127, 181, 2_257):
        word = [s * (1 << e) for e, s in signed_digits(n)]
        for modulus in (3, 5, 9, 15):
            brute = [[0] * modulus for _ in range(modulus)]
            for coloring in product(range(3), repeat=len(word)):
                s = sum(x for x, color in zip(word, coloring) if color == 1)
                t = sum(x for x, color in zip(word, coloring) if color == 2)
                brute[s % modulus][t % modulus] += 1
            assert histogram(word, modulus) == brute


def synthetic_word(weight):
    digits = [
        (2047 * i // (weight - 1), -1 if i % 7 in (1, 3) and i != weight - 1 else 1)
        for i in range(weight)
    ]
    n = sum(sign * (1 << e) for e, sign in digits)
    assert n.bit_length() == 2048 and gcd(n, 15) == 1
    assert list(signed_digits(n)) == digits
    return n, [sign * (1 << e) for e, sign in digits]


def main():
    small_controls()
    print("16 modular histograms agree with independent enumeration.")
    controls = ((64, 5, 3, 1, 100), (512, 15, 2, 14, 1000), (672, 15, 2, 1, 1000))
    for weight, modulus, numerator, error_num, error_den in controls:
        n, word = synthetic_word(weight)
        surviving, total = counts(n, word, modulus)
        difference = abs(5 * surviving - numerator * total)
        assert error_den * difference < error_num * 5 * total
        # The reference denominator is five for both 3/5 and 2/5.
        error = "exact" if not difference else f"≤2^-{(5 * total // difference).bit_length() - 1}"
        print(f"weight={weight} modulus={modulus} N_mod_m={n % modulus} "
              f"surviving={surviving / total:.12%} absolute_error={error}")


if __name__ == "__main__":
    main()
