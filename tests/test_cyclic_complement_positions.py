"""Independent direct checks for the cyclic compatibility and partner counts."""

import json
from collections import Counter
from itertools import combinations
import unittest

from experiments.cyclic_complement_positions import (
    cyclic_mask, measure, row_candidates, supported_distances, visible_rank,
)
from experiments.sparse_complement_positions import FIXTURE


def bits(x):
    return {i for i in range(x.bit_length()) if x & (1 << i)}


def new_work():
    return dict(prepared_masks=0, prefix_checks=0, partner_checks=0)


def admits(low, residue, h, chosen, b):
    """Direct set definition for one complete support and one partner weight."""
    w = 1+len(chosen)
    remaining = w*b-len(bits(low))
    if remaining < 0:
        return False
    pool = {j for j in range(1, h-1) if h-j < remaining or
            any(j <= s <= j+remaining for s in bits(low))}
    if not set(chosen) <= pool or len(pool) < b-1:
        return False
    terms = (w-1)*(b-1)
    if terms == 0:
        return residue == 0
    if terms >= h:
        return True
    slack = terms-len(bits(residue))
    if residue == 0 or slack < 0:
        return False
    partners = [j for j in pool if all(any((s-i-j) % h <= slack for s in bits(residue))
                                        for i in chosen)]
    return len(partners) >= b-1


class CyclicComplementPositions(unittest.TestCase):
    def test_wrapped_pair_sums_with_one_carry(self):
        case = next(row for row in json.loads(FIXTURE.read_text())
                    if row["id"] == "sparse-complement-cyclic-carry-2048")
        n = int(case["n"])
        h, radix = 1024, 2**1024
        left, right = (496, 929, 960), (516, 949, 1015)
        p, q = (radix-1-sum(1 << i for i in support) for support in (left, right))
        self.assertEqual(p*q, n)
        wrapped = Counter((i+j) % h for i in left for j in right)
        self.assertEqual({i: count for i, count in wrapped.items() if count > 1}, {421: 2})
        residue = n % (radix-1)
        self.assertEqual(bits(residue), (set(wrapped)-{421}) | {422})
        self.assertNotIn(422, wrapped)
        words = [radix-1-sum(1 << i for i in support) for w in range(1, 5)
                 for support in row_candidates(n % radix, residue, h, w, new_work())]
        self.assertEqual(len(words), 28)
        self.assertEqual([(i, f) for i, f in enumerate(words, 1) if n % f == 0], [(12, p), (15, q)])
        observed = measure(n)
        self.assertEqual((observed["divisions"], observed["prefix_checks"], observed["factor"]),
                         (12, 1046, p))

    def test_exact_small_semantics(self):
        for h in range(3, 7):
            radix = 1 << h
            words = range(1, radix//2, 2)
            for x in words:
                for y in words:
                    n = (radix-x)*(radix-y)
                    low, residue = n % radix, n % (radix-1)
                    w = len(bits(x))
                    if max(w, len(bits(y))) > 4:
                        continue
                    possibilities = [z for z in combinations(range(1, h-1), w-1)
                                     if any(admits(low, residue, h, z, b) for b in range(1, 5))]
                    actual = list(row_candidates(low, residue, h, w, new_work()))
                    self.assertEqual(actual, possibilities)
                    self.assertIn(tuple(sorted(bits(x)-{0})), actual)

    def test_zero_and_dense_rows(self):
        self.assertIsNone(cyclic_mask(0, 6, 5))
        self.assertIsNone(cyclic_mask(1, 6, 0))
        self.assertEqual(cyclic_mask(0, 6, 0), 63)
        # 49*45, complements 15 and 19. Six stripped terms sum to 0 modulo 63.
        n = 49*45
        self.assertEqual(n % 63, 0)
        self.assertIn((1, 2, 3), row_candidates(n % 64, 0, 6, 4, new_work()))
        # The complement 1 gives residue zero without any stripped terms.
        self.assertIn((), row_candidates(63*57 % 64, 0, 6, 1, new_work()))

    def test_pairwise_distance_does_not_guarantee_common_partners(self):
        support = cyclic_mask(63, 8, 6)
        allowed = [{j for j in range(1, 7) if support & (1 << ((i+j) % 8))}
                   for i in (1, 2, 4)]
        self.assertEqual([len(s & t) for s, t in combinations(allowed, 2)], [3, 2, 2])
        self.assertEqual(set.intersection(*allowed), {1})

    def test_synthetic_fixture_counts(self):
        expected = {
            "sparse-complement-low-198": ([0, 0, 7, 0], 40, 32, 64, [0, 0, 30, 1047],
                                          (None, None), [19, 30], [0, 98]),
            "sparse-complement-low-2048": ([0, 0, 0, 1], 67, 50, 50, [0, 0, 0, 2],
                                           (3, 18), [62, 65, 130, 195, 205, 267], [0]),
            "sparse-complement-mixed-2048": ([0, 0, 0, 1], 55, 33, 33, [0, 0, 0, 2],
                                             (3, 40), [1, 65, 278, 279, 439, 504], [0]),
            "sparse-complement-hidden-2048": ([0, 0, 0, 1], 57, 40, 40, [0, 0, 0, 2],
                                              (None, None), [33, 61, 93, 154, 458, 491], [0]),
        }
        cases = {case["id"]: case for case in json.loads(FIXTURE.read_text())}
        for name, (trials, prep, prefixes, checks, full, ranks, distances, shifts) in expected.items():
            with self.subTest(case=name):
                n = int(cases[name]["n"])
                result = measure(n)
                self.assertEqual(result["divisions_by_weight"], trials)
                self.assertEqual((result["divisions"], result["prepared_masks"], result["prefix_checks"],
                                  result["partner_checks"]), (sum(trials), prep, prefixes, checks))
                p, q = result["factor"], result["cofactor"]
                self.assertEqual(p*q, n)
                self.assertEqual(sorted((p, q)), sorted(map(int, cases[name]["factors"])))
                self.assertEqual((visible_rank(n, p), visible_rank(n, q)), ranks)
                h = (n.bit_length()+1)//2
                radix = 1 << h
                low, residue = n % radix, n % (radix-1)
                self.assertEqual([len(list(row_candidates(low, residue, h, w, new_work())))
                                  for w in range(1, 5)], full)
                left, right = bits(radix-p)-{0}, bits(radix-q)-{0}
                mask = cyclic_mask(residue, h, len(left)*len(right))
                self.assertEqual(supported_distances(mask, h, len(right)), distances)
                true_distances = {min(abs(i-j), h-abs(i-j))
                                  for side in (left, right) for i, j in combinations(side, 2)}
                self.assertEqual(set(distances), true_distances)
                slack = (1+len(left))*(1+len(right))-len(bits(low))
                prior = {j for j in range(1, h-1)
                         if h-j < slack or any(j <= s <= j+slack for s in bits(low))}
                viable = [t for t in range(h) if all((i+t) % h in prior for i in left)
                          and all((j-t) % h in prior for j in right)]
                self.assertEqual(viable, shifts)
