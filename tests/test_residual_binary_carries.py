"""Independent bit-mask census for the two equal-width residual carry filters."""

from collections import Counter
from itertools import combinations
from math import isqrt
import unittest


def weight(n):
    return bin(n).count("1")


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def support(n, terms):
    result = 0
    for distance in range(terms - weight(n) + 1):
        result |= n >> distance
    return result


def candidates(n, a, stage, work):
    h = (n.bit_length() + 1) // 2 - 1
    ends = (1 << h) + 1
    terms = a * ((weight(n) + 8) // a)
    prior = support(n, terms) & ((1 << h) - 2)
    if stage != "plain":
        residual = n - ends**2
        if residual < 0 or weight(residual) > terms - 4:
            return
        allowed = support(residual, terms - 4)
        prior &= allowed & (allowed >> h)
        if stage == "partner" and a == 2:
            work["partner"] += 1
            if weight(residual) + 4 > a * (2 + weight(prior)):
                return

    if a == 2 or stage in ("plain", "endpoints"):
        for choice in combinations(indices(prior), a - 2):
            yield ends + sum(1 << j for j in choice)
        return

    for i in indices(prior):
        later = prior & ~((1 << (i + 1)) - 1)
        if a == 4 and not later:
            break
        work["prefix"] += 1
        partial = ends + (1 << i)
        residual = n - partial * ends
        if residual < 0 or weight(residual) > terms - 6:
            continue
        allowed = support(residual, terms - 6)
        endpoint_shifts = allowed & (allowed >> h)
        if stage == "partner":
            work["partner"] += 1
            partner = prior & endpoint_shifts & (allowed >> i)
            if weight(residual) + 6 > a * (2 + weight(partner)):
                continue
        if a == 3:
            yield partial
        else:
            for j in indices(later & endpoint_shifts):
                yield partial + (1 << j)


def census(n, stage):
    work = Counter()
    full_rows = []
    first = None
    for a in (2, 3, 4):
        trials = 0
        for word in candidates(n, a, stage, work):
            trials += 1
            other, remainder = divmod(n, word)
            if first is None and remainder == 0:
                if weight(other) <= (weight(n) + 8) // a and other.bit_length() == word.bit_length():
                    first = (full_rows + [trials], work["prefix"], work["partner"], word)
        full_rows.append(trials)
    return full_rows, first


class ResidualBinaryCarries(unittest.TestCase):
    def test_selected_full_width_samples(self):
        first = sum(1 << i for i in (0, 489, 548, 877, 1023, 1024, 1037, 1425, 1511,
                                     1512, 1570, 1571, 1899, 1900, 2044, 2047))
        second = sum(1 << i for i in (0, 492, 732, 832, 906, 1023, 1024, 1398, 1512, 1515,
                                      1638, 1738, 1752, 1755, 1852, 1855, 1926, 1927, 1928,
                                      1929, 2040, 2041, 2042, 2047))
        controls = [
            (first, [495, 301, 110, 93], [631, 379, 132, 111],
             [1, 11, 99], [1, 11, 81], 41, 25, 2**1023 + 2**1022 + 2**548 + 1),
            (second, [951, 569, 229, 123], [981, 586, 240, 130],
             [1, 6, 123], [1, 6, 116], 52, 40, 2**1023 + 2**1020 + 2**906 + 1),
        ]
        for n, hits, full, last_full, last_hit, prefixes, checks, expected in controls:
            for i, stage in enumerate(("plain", "endpoints", "prefix", "partner")):
                with self.subTest(sample=weight(n), stage=stage):
                    rows, (hit_rows, used, room, word) = census(n, stage)
                    self.assertEqual((sum(rows), sum(hit_rows), word), (full[i], hits[i], expected))
                    if stage == "partner":
                        self.assertEqual((rows, hit_rows, used, room), (last_full, last_hit, prefixes, checks))

    def test_small_sequential_comparison(self):
        n = 8_951_681
        p, q = 2689, 3329
        self.assertEqual(p * q, n)
        for prime in (p, q):
            self.assertTrue(all(prime % d for d in range(2, isqrt(prime) + 1)))
        self.assertEqual((p + q) // 2 - isqrt(n), 18)
        for stage, full, reached in [("plain", 56, 52), ("endpoints", 45, 41),
                                     ("prefix", 23, 19), ("partner", 14, 10)]:
            rows, (hit, prefixes, checks, word) = census(n, stage)
            self.assertEqual((sum(rows), sum(hit), word), (full, reached, p))
            if stage == "partner":
                self.assertEqual((hit, prefixes, checks), ([1, 4, 5], 14, 12))

    def test_no_promised_word_removed(self):
        checked = 0
        for width in range(3, 8):
            words = range(2**(width - 1) + 1, 2**width, 2)
            for p in words:
                a = weight(p)
                if a > 4:
                    continue
                for q in words:
                    n = p * q
                    if a * weight(q) - weight(n) <= 8:
                        self.assertIn(p, candidates(n, a, "partner", Counter()))
                        checked += 1
        self.assertEqual(checked, 437)
