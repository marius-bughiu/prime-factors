import unittest
from collections import Counter

from experiments.tilted_shears import budget, candidates, control, layout


class TiltedShearsTests(unittest.TestCase):
    def test_exact_budget(self):
        costs = budget()
        self.assertEqual(costs['periods'], (2410320,482065,16872231))
        self.assertEqual(costs['extra'], 7*costs['replacement_limit'])
        self.assertEqual(costs['records'], costs['babies']+costs['retained']+costs['extra'])
        self.assertLess(100000*costs['records'], 99962*costs['original'])
        self.assertLess(costs['original'], 2**404)

    def test_true_shift(self):
        K, _, _, rows = layout(2119867,437,True,Counter(),2048)
        self.assertEqual(rows[177], (57,57,174876))
        alternatives = list(candidates(2119867,437,2048,1455,177,57,57,K,[19,23]))
        self.assertEqual(len(alternatives),10)
        self.assertTrue(all(a%19 for _,a,_ in alternatives))
        self.assertLessEqual(sum(h for h,_,_ in alternatives),1)
        self.assertEqual(min(alternatives), (0,79,-13))

    def test_product_only_replay(self):
        factors,work,switched = control(2119867)
        self.assertEqual(factors,[1051,2017])
        self.assertEqual(switched[177],(79,-13,56808,1))
        self.assertEqual((work['rows'],work['replaced'],work['pair_gcds']),(396,56,396))
        self.assertEqual((work['alternatives'],work['local_tests']),(560,1912))
