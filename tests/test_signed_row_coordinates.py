"""Enumerate fixed-product row classes independently of their quadratic-residue graph."""

import unittest
from collections import Counter, defaultdict
from itertools import combinations, product


def row_classes(d, n):
    groups = defaultdict(set)
    reciprocal = pow(4*n, -1, d)
    for a in range(1, d):
        b = n*pow(a, -1, d) % d
        groups[(a+b)**2*reciprocal % d].add((a, b))
    return groups


class SignedRowCoordinatesTest(unittest.TestCase):
    def test_signed_relations_and_class_sizes(self):
        for d in (3, 5, 7, 11, 17, 29, 41):
            for n in range(1, d):
                groups = row_classes(d, n)
                squares = {i*i % d for i in range(d)}
                self.assertEqual(set(groups), {t for t in range(d) if n*t % d in squares and n*(t-1) % d in squares})
                for members in groups.values():
                    a, b = next(iter(members))
                    self.assertEqual(members, {(a, b), (b, a), (-a % d, -b % d), (-b % d, -a % d)})
                for t, u in combinations(groups, 2):
                    a, b = next(iter(groups[t]))
                    c, e = next(iter(groups[u]))
                    relation = any((a+i*b+j*c+k*e) % d == 0 for i, j, k in product((-1, 1), repeat=3))
                    self.assertEqual(relation, (t-u) % d in (1, d-1))

    def test_public_graph_and_measured_words(self):
        d = 1019
        for n in (1, 2):
            groups = row_classes(d, n)
            edges = {t for t in groups if (t+1) % d in groups}
            starts = [t for t in groups if (t-1) % d not in groups]
            runs = []
            for start in starts:
                i = start
                while i % d in groups:
                    i += 1
                runs.append(i-start)
            # On a path of length r vertices, taking alternate vertices attains the upper bound.
            max_independent = sum((length+1)//2 for length in runs)
            words = Counter()
            for members in groups.values():
                a, b = next(iter(members))
                words[tuple(((j*a % d)+(j*b % d)) % 2 for j in range(1, (d+2)//3+1))] += 1
            self.assertEqual((len(groups), len(edges), len(runs), max(runs)), (255, 127, 128, 8))
            self.assertEqual((len(groups)-(len(edges)+1)//2, max_independent, max(words.values())), (191, 169, 1))
        known = row_classes(257, 24)
        self.assertIn((4, 6), known[76])
        self.assertIn((2, 12), known[77])
