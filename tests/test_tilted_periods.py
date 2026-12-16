from collections import Counter
import unittest

from experiments.tilted_periods import account, budget, build, control, evaluate
from experiments.wide_modulus import product_tree, values_on_tree


class TestTiltedPeriods(unittest.TestCase):
    def test_scale(self):
        c = budget()
        b = c['positions']
        self.assertEqual((c['groups'],c['shift_powers']), (10,158))
        self.assertEqual(c['products'], c['first_period']+157)
        self.assertEqual(c['scaled_degrees'], b-c['first_period'])
        self.assertLess(1000*c['shared_degree'], 5603*b)
        self.assertLess(401*b, c['balanced_degree'])
        self.assertLess(2000*c['query_coefficients'], 17741*b)

    def test_control(self):
        factors, work, price, hits = control()
        self.assertEqual(factors, [106000001,121000003])
        self.assertEqual(hits, [(181,121000003),(456,106000001)])
        self.assertEqual((work['giant_roots'],work['evaluation_gcds']), (120,537))
        self.assertEqual((work['build_mults'], work['query_mults']), (920,1320))
        self.assertEqual((work['products'],work['shared_degree']), (84,2423))
        self.assertEqual((price['balanced_degree'],price['expanded_degree']), (5267,5313))

    def test_shared_tree_even_for_zero_divisors(self):
        for n in (15, 35, 101):
            for q in (0,1,2,3,5):
                for w in (1,2,3,4,5,8,11,15):
                    first = {w:[(0,3),(1,3),(2,7)]}
                    first.setdefault(2,[]).append((3,4))
                    expected = {i+4*k:x*pow(q,k,n)%n for a,rows in first.items()
                                for i,x in rows for k in range(a)}
                    work = Counter()
                    tree = build(first,q,4,n,work)
                    full = product_tree(list(expected.values()),n)
                    price = account([3,1],[w,2])
                    self.assertEqual(full[-1][0],tree.poly)
                    self.assertEqual(price['products'],work['products'])
                    self.assertEqual(price['shared_degree'],work['shared_degree'])
                    for f in ([1],[3,4,1],list(range(12))*5):
                        self.assertEqual(dict(evaluate(f,tree,n,work)),
                                         dict(zip(expected,values_on_tree(f,full,n))))
