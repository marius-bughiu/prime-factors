import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations

from experiments import coupled_divisor_bins as coupled
from experiments import triple_divisor_bins as triple


def reference_first(n, bound):
    """Direct determinants on all triples, without dropping singleton rows or testing supports."""
    divisors = [[] for _ in range(4*n+1)]
    for d in range(1, 4*n+1):
        for m in range(d, 4*n+1, d):
            divisors[m].append(d)
    terms = []
    for degree in range(2, 4*n+1):
        rest = degree
        for p in (2, 3):
            while rest % p == 0:
                rest //= p
        if rest == n or len(divisors[rest]) > 2:
            terms.append((degree, rest, sum(divisors[degree//rest])))
    for m in range(1, bound+1):
        rows = [Counter() for _ in range(m)]
        for degree, core, gain in terms:
            rows[degree % m][core] += gain
        for a, b, c in combinations(rows, 3):
            if not (a[n] or b[n] or c[n]):
                continue
            cores = (a.keys() | b.keys() | c.keys()) - {n}
            if len(cores) < 2:
                continue
            pivot = min(cores)
            for t in cores:
                u = b[pivot]*c[t]-b[t]*c[pivot]
                v = c[pivot]*a[t]-c[t]*a[pivot]
                w = a[pivot]*b[t]-a[t]*b[pivot]
                if u or v or w:
                    break
            if u and v and w and u*a[n]+v*b[n]+w*c[n] and all(u*a[t]+v*b[t]+w*c[t] == 0 for t in cores):
                return m
    return None


class TripleDivisorBinTests(unittest.TestCase):
    def test_pruning_preserves_first_period_on_small_products(self):
        for n, expected in ((35, 17), (55, 12), (77, 25)):
            with self.subTest(n=n):
                terms, _ = coupled.prepare(n)
                selected, _, work = triple.search(n, terms, expected)
                self.assertEqual(selected.period, reference_first(n, expected))
                self.assertEqual(selected.period, expected)
                self.assertGreater(work['peeled_rows'], 0)
                self.assertEqual(work['degree_mod_classifications'], expected*(4*n-1))

    def test_recursive_peeling_removes_new_singleton_columns(self):
        rows = [Counter({25: 2, 35: 3, 221: 1}), Counter({35: 5, 55: 1}), Counter({55: 7})]
        work = Counter()
        live, _, _ = triple.peel(221, rows, work)
        self.assertEqual(live, [])
        self.assertEqual(work['incidences_removed'], 5)
        self.assertEqual(work['peeled_rows'], 3)

    def test_rank_rules_and_target_gain(self):
        rank_one = [Counter({25: s, 35: 2*s}) for s in (1, 2, 3)]
        self.assertIsNone(triple.null_weights(rank_one, [25, 35], Counter()))
        rank_three = [Counter({25: 1, 35: 1}), Counter({35: 1, 55: 1}), Counter({25: 1, 55: 1})]
        self.assertIsNone(triple.null_weights(rank_three, [25, 35, 55], Counter()))
        terms = [(3, 0, 25, 1), (4, 0, 35, 1), (5, 0, 25, 1), (5, 0, 35, 1),
                 (3, 0, 221, 1), (4, 0, 221, 1), (5, 0, 221, 2)]
        # The three nuisance rows are (1,0), (0,1), (1,1). Their only relation
        # annihilates the target too, so even three nonzero weights are insufficient.
        self.assertIsNone(triple.search(221, terms, 3)[0])

    def test_signed_identity_and_failed_raw_replay(self):
        for n, limit, factors in ((221, 56, ['13', '17']), (323, 105, ['17', '19'])):
            terms, _ = coupled.prepare(n)
            selected, equations, _ = triple.search(n, terms, limit)
            row = triple.replay(n, selected, equations, factors)
            self.assertEqual(row['normalized_projection']['result']['factors'], factors)
            if n == 221:
                self.assertEqual((selected.weights, selected.gain, selected.intercept), ((-7, 15, -28), 105, -185247))
                self.assertEqual(selected.amplification, Fraction(10, 21))
                self.assertEqual(row['raw_complex']['result']['factors'], factors)
                self.assertEqual(row['exact_bins'], [9499, 8352, 8603])
            else:
                self.assertEqual(row['raw_complex']['result']['even_interval'], [34, 40])
                self.assertIsNone(row['raw_complex']['result']['factors'])
