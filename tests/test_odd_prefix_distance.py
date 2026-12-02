"""Bounded controls for distances between odd-prime half-grid parity words."""

from itertools import combinations
import unittest


def odd_lift(residue, modulus):
    return residue if residue % 2 else residue + modulus


def floor_column(residue, modulus):
    ending = odd_lift(residue, modulus)
    return sum(
        ((site * ending // modulus) % 2) << (site - 1)
        for site in range(1, modulus // 2 + 1)
    )


class OddPrefixDistanceTest(unittest.TestCase):
    def test_equal_product_family(self):
        for prime in (5, 7, 11, 13, 17, 19, 23, 89, 251, 601):
            with self.subTest(prime=prime):
                word = 0
                for ending in (1, 12, 3, 4):
                    word ^= floor_column(ending % prime, prime)
                quotient, remainder = divmod(prime, 24)
                residual = 0 if remainder <= 5 else 4 if remainder <= 17 else 8
                self.assertEqual(2 * bin(word).count("1"), 8 * quotient + residual)

    def test_minimum_distances_at_two_primes(self):
        for prime, minimum in ((17, 2), (89, 14)):
            with self.subTest(prime=prime):
                columns = [floor_column(a, prime) for a in range(prime)]
                rows = [set() for _ in range(prime)]
                for a in range(1, prime):
                    for b in range(a, prime):
                        rows[a * b % prime].add(columns[a] ^ columns[b])
                self.assertEqual(
                    min(
                        bin(left ^ right).count("1")
                        for words in rows
                        for left, right in combinations(words, 2)
                    ),
                    minimum,
                )

    def test_equal_product_nonresonant_prime_pairs(self):
        width = 65537
        left = (917519, 983063)
        right = (4915277, 4915279)
        self.assertEqual(tuple(p % width for p in left + right), (1, 8, 2, 4))
        self.assertEqual(left[0] * left[1] % (2 * width), 65545)
        self.assertEqual(right[0] * right[1] % (2 * width), 65545)

        def reading(pair, j):
            p, q = pair
            return (j * (p*q) // width - j*p // width - j*q // width + j // width) % 2

        differing = sum(reading(left, j) != reading(right, j) for j in range(1, width // 2 + 1))
        self.assertEqual(differing, 16384)

    def test_minimum_across_all_classes_at_width_257(self):
        width = 257
        columns = [floor_column(a, width) for a in range(width)]
        minimum = width
        comparisons = 0
        attaining = 0
        for residue in range(1, width):
            words = {}
            for a in range(1, width):
                b = residue * pow(a, -1, width) % width
                orbit = min((a, b), (b, a), (width-a, width-b), (width-b, width-a))
                word = columns[a] ^ columns[b]
                self.assertEqual(words.setdefault(orbit, word), word)
            for left, right in combinations(words.values(), 2):
                distance = bin(left ^ right).count("1")
                comparisons += 1
                if distance < minimum:
                    minimum, attaining = distance, 0
                if distance == minimum:
                    attaining += 1
        self.assertEqual((minimum, attaining, comparisons), (42, 256, 524288))

    def test_products_realizing_the_minimum(self):
        def prefix_word(p, q):
            n = p*q
            self.assertEqual(n % 514, 3)
            word = 0
            for j in range(1, 129):
                end = j*n//257
                units = end - end//p - end//q + end//n
                word |= (units % 2) << (j - 1)
            return word

        diff = prefix_word(2699, 2833) ^ prefix_word(2957, 3343)
        self.assertEqual(bin(diff).count("1"), 42)
