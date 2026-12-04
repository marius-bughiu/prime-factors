"""Independent support enumeration and ordinary arithmetic on bounded public inputs."""

from itertools import combinations
from math import comb, gcd, isqrt
import unittest


# Binary representation of the public product, independent of the two expected primes.
PUBLIC_BITS = (0, 489, 548, 877, 1023, 1024, 1037, 1425, 1511, 1512,
               1570, 1571, 1899, 1900, 2044, 2047)
N = sum(1 << position for position in PUBLIC_BITS)
SEPARATED_BITS = (0, 492, 732, 832, 906, 1023, 1024, 1398, 1512, 1515, 1638, 1738,
                  1752, 1755, 1852, 1855, 1926, 1927, 1928, 1929, 2040, 2041, 2042, 2047)
SEPARATED_N = sum(1 << position for position in SEPARATED_BITS)


def possible_bits(n, term_budget):
    occupied = [i for i in range(n.bit_length()) if n & (1 << i)]
    deficit = term_budget - len(occupied)
    if deficit < 0:
        return set()
    return {i for end in occupied for i in range(max(0, end - deficit), end + 1)}


def weight_four_candidates(n, width, partner_weight_cap):
    positions = possible_bits(n, 4 * partner_weight_cap)
    interior = sorted(i for i in positions if 0 < i < width - 1)
    ends = (1 << (width - 1)) + 1
    return interior, [ends + (1 << i) + (1 << j) for i, j in combinations(interior, 2)]


class SparseProductPositions(unittest.TestCase):
    def test_bounded_coverage(self):
        for width in range(4, 8):
            odd_words = range((1 << (width - 1)) + 1, 1 << width, 2)
            for p in odd_words:
                if bin(p).count('1') != 4:
                    continue
                for q in odd_words:
                    if bin(q).count('1') <= 5:
                        _, candidates = weight_four_candidates(p * q, width, 5)
                        self.assertIn(p, candidates)

    def test_public_full_width_search(self):
        interior, candidates = weight_four_candidates(N, 1024, 5)
        self.assertEqual(N.bit_length(), 2048)
        self.assertEqual(len(PUBLIC_BITS), 16)
        self.assertEqual(interior, [*range(485, 490), *range(544, 549),
                                    *range(873, 878), *range(1019, 1023)])
        self.assertEqual((comb(1022, 2), len(candidates), len(set(candidates))), (521731, 171, 171))
        divisions = [(i, f) for i, f in enumerate(candidates, 1) if N % f == 0]
        gcds = [(i, gcd(f, N)) for i, f in enumerate(candidates, 1)]
        proper = [(i, g) for i, g in gcds if 1 < g < N]
        self.assertEqual(divisions, proper)
        self.assertEqual([i for i, _ in divisions], [135])
        factor = divisions[0][1]
        other = N // factor
        self.assertEqual(factor, 2**1023 + 2**1022 + 2**548 + 1)
        self.assertEqual(other, 2**1023 + 2**1022 + 2**877 + 2**489 + 1)
        self.assertEqual(((factor + other)//2 - isqrt(N)).bit_length(), 728)

    def test_second_product_without_first_sum_lift(self):
        n = SEPARATED_N
        positions, candidates = weight_four_candidates(n, 1024, 8)
        self.assertEqual((n.bit_length(), gcd(N, n), 4 * 8 - len(SEPARATED_BITS)), (2048, 1, 8))
        self.assertEqual((len(positions), len(candidates)), (44, 946))
        hits = [(i, f) for i, f in enumerate(candidates, 1) if n % f == 0]
        self.assertEqual([i for i, _ in hits], [916])
        small = hits[0][1]
        large = n // small
        self.assertEqual(small, 2**1023 + 2**1020 + 2**906 + 1)
        self.assertEqual(large, sum(2**i for i in (0, 492, 732, 832, 1020, 1021, 1022, 1023)))

        modulus = (n - 1) & -(n - 1)
        lower = isqrt(4 * n - 1) + 1
        first = lower + (n + 1 - lower) % modulus**2
        self.assertEqual(modulus, 2**492)
        self.assertEqual(divmod(small + large - first, modulus**2), (52_371_107_912, 0))
        first_discriminant = first**2 - 4*n
        self.assertNotEqual(isqrt(first_discriminant)**2, first_discriminant)

        widths = range(n.bit_length()//4 + 1, (n.bit_length() + 1)//2 + 1)
        square_tests = 0
        for k in widths:
            radix = 1 << k
            high = (2*n + radix**2) // (2*radix**2)
            middle = (2*n + radix) // (2*radix)
            discriminant = (high*radix + middle)**2 - 4*high*n
            if high > 0 and discriminant >= 0:
                square_tests += 1
                self.assertNotEqual(isqrt(discriminant)**2, discriminant)
        self.assertEqual((len(widths), square_tests), (512, 325))

    def test_fixed_eight_carry_rule_on_both_products(self):
        for n, expected_rows in ((N, [1, 35, 459]), (SEPARATED_N, [1, 34, 916])):
            width = (n.bit_length() + 1) // 2
            product_weight = bin(n).count("1")
            trials = []
            found = False
            for weight in (2, 3, 4):
                partner_cap = (product_weight + 8) // weight
                allowed = possible_bits(n, weight * partner_cap)
                interior = sorted(i for i in allowed if 0 < i < width - 1)
                row_trials = 0
                for indices in combinations(interior, weight - 2):
                    row_trials += 1
                    candidate = (1 << (width - 1)) + 1 + sum(1 << i for i in indices)
                    other, remainder = divmod(n, candidate)
                    if remainder == 0 and bin(other).count("1") <= partner_cap:
                        found = True
                        break
                trials.append(row_trials)
                if found:
                    break
            self.assertTrue(found)
            self.assertEqual(trials, expected_rows)

    def test_raw_radix_control(self):
        # At greater widths the leading coefficient, middle digit and candidate stay zero.
        for k in range(1, N.bit_length() + 1):
            radix = 1 << k
            quotient, low = divmod(N, radix)
            high, middle = divmod(quotient, radix)
            discriminant = middle**2 - 4 * high * low
            candidate = high * radix + (middle + isqrt(max(0, discriminant))) // 2
            self.assertIn(gcd(candidate, N), (1, N))

    def test_common_remainder_control(self):
        # This comparison takes only N as an input to its guessed factor sum.
        modulus = (N - 1) & -(N - 1)
        lower = isqrt(4 * N - 1) + 1
        total = lower + (N + 1 - lower) % (modulus * modulus)
        gap_squared = total * total - 4 * N
        gap = isqrt(gap_squared)
        self.assertEqual((modulus, (total - lower).bit_length()), (2**489, 729))
        self.assertEqual(gap * gap, gap_squared)
        small, large = (total - gap)//2, (total + gap)//2
        self.assertEqual(small * large, N)
        self.assertEqual((small % modulus, large % modulus), (1, 1))

    def test_full_width_promise_population(self):
        four_bits = comb(1022, 2)
        at_most_five_bits = sum(comb(1022, j) for j in range(4))
        number_of_pairs = four_bits * at_most_five_bits
        self.assertEqual(number_of_pairs, 92_821_837_329_914)
        self.assertLess(number_of_pairs * 21_000_000 * 2**1975, 2**2046)

    def test_product_weight_does_not_imply_factor_weights(self):
        n = 2320997729
        self.assertEqual(n, 48017 * 48337)
        for p in (48017, 48337):
            self.assertTrue(all(p % d for d in range(2, isqrt(p) + 1)))
            self.assertEqual((p.bit_length(), bin(p).count('1')), (16, 9))
        self.assertEqual((n.bit_length(), bin(n).count('1')), (32, 16))
        _, candidates = weight_four_candidates(n, 16, 5)
        self.assertTrue(all(n % f != 0 for f in candidates))
