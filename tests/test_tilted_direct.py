import unittest
from collections import Counter
from itertools import product

from experiments.sieve_forecast import primes_through
from experiments.tilted_direct import _plan, control, cost, direct_rows
from experiments.tilted_direct_shift import _sides, control as shifted_control, factor_control, shifted_rows


class TiltedDirectTests(unittest.TestCase):
    def test_all_literal_unions(self):
        for active in range(1,5):
            labels = list(range(1,active+1))
            for options in product(((),(False,),(True,),(False,True)),repeat=active):
                literals = [(i,b) for i,opts in enumerate(options) for b in opts]
                if not literals:
                    literals = [None]
                order,mask,start = _plan(labels,literals,Counter())
                got = set()
                for k in range(start,1<<active):
                    signs = mask ^ k ^ (k>>1)
                    word = tuple(bool(signs>>order.index(i)&1) for i in range(active))
                    self.assertNotIn(word,got)
                    got.add(word)
                want = {word for word in product((False,True),repeat=active)
                        if literals==[None] or any(word[i]==b for i,b in literals)}
                self.assertEqual(got,want)
                # Reconstruct the union separately for each possible pivot.
                for pivot in range(active):
                    for initial in (False,True):
                        by_side = set()
                        for flip,(order,mask,start) in _sides(labels,literals,pivot,initial,Counter()):
                            self.assertNotIn(pivot,order)
                            for k in range(start,1<<len(order)):
                                signs = mask ^ k ^ (k>>1)
                                word = tuple(bool(flip ^ initial) if i==pivot else
                                             bool(signs>>order.index(i)&1) for i in range(active))
                                self.assertNotIn(word,by_side)
                                by_side.add(word)
                        self.assertEqual(by_side,want)

    def test_all_original_rows(self):
        cases = ((3003646245373021,2**26), (173153,512), (1583**2,2048), (2296933,2048))
        for n,P in cases:
            for ps in ((5,), (13,7), (11,7,5), (5,13,7,11)):
                rows,work = control(n,P,ps)
                self.assertLessEqual(work['outputs'],rows)
                for sel in ((),ps,ps[-1:]):
                    check = shifted_control(n,P,ps,sel)
                    self.assertEqual(check['outputs'],work['outputs'])
                    self.assertLessEqual(check['walks'],2*check['groups'])
                    self.assertEqual(check['power_products']+check['walks'],check['outputs'])
                    self.assertLessEqual(check['setup_powers'],(4*len(ps)+2)*check['groups'])
        rows,work = control(2605801920100037,2**26,(17,13,11,7,5))
        self.assertEqual((rows,work['slopes'],work['groups'],work['outputs']),
                         (23040,1440,1185,18840))
        self.assertTrue(all(work[k] for k in ('zero_pivots','conflicts','multiple_literals')))

    def test_product_only_recovery(self):
        factors,work,hits = factor_control(3003646245373021)
        self.assertEqual(factors,[52310057,57420053])
        self.assertEqual(hits,[(11,-11,1,-1,-317317044,105,-56209956,52310057,True)])
        self.assertEqual((work['groups'],work['outputs'],work['setup_powers']),(27,106,241))
        self.assertEqual((work['power_products'],work['extra_products']),(77,12))

    def test_costs_and_inputs(self):
        old = cost()
        other = cost([p for p in primes_through(311)[2:] if p not in (17,41)])
        for data in (old,other):
            self.assertLess(data['slopes'],2**343)
            self.assertLess(data['shifted_setup_powers'],2**351)
            self.assertLess(data['gauss_steps'],2**353)
        self.assertEqual((old['digit_inverses'],other['digit_inverses']),(4258,4385))
        for ps in ((),(3,5),(5,5),(5,9)):
            with self.assertRaises(ValueError):
                list(direct_rows(2296933,ps,2048,Counter()))
        with self.assertRaises(ValueError):
            list(shifted_rows(2296933,(5,7),2048,(5,5),2,Counter()))
