import json
from collections import Counter
from math import prod
from pathlib import Path
import unittest

from experiments.tilted_direct_shift import control
from experiments.tilted_lifted import bands, certificate, images, replay, table
from experiments.tilted_outside import certificate as previous


class TiltedLiftedTests(unittest.TestCase):
    def test_both_centers_and_all_units(self):
        for r in (7,11,19,23):
            square,keep = images(r,True,True)
            small,old = images(r,False,True)
            self.assertEqual(len(square),r*(r-1)//2+1)
            self.assertEqual(len(keep),r*(3*r+3)//4-2*(r-1))
            self.assertEqual({x%r for x in square},small)
            self.assertEqual({x%r for x in keep},old)
            self.assertEqual({x for x in keep if x%r in (0,r-1)}, {0,r*r-1})
            for g in range(1,r):
                eta = 0 if g in small else -1
                self.assertTrue(all((g*y*y+eta)%(r*r) in keep for y in range(r*r)))

    def test_sparse_walk_equals_full_union(self):
        selected,extra = (11,7),(7,17)
        plan = [(0,119,1,238),(1,7,3,21),(2,1,9,6)]
        rows = list(bands(selected,extra,plan,3886))
        work = Counter()
        actual = dict(table(1009,2,selected,extra,rows,work))
        self.assertEqual(len(actual),work['babies'])
        # Dense independent comparison also checks all partial leading periods.
        expected = set()
        for last,digits,_,w,*_ in rows:
            local = [(r*r if r in digits else r,*images(r,r in digits,r==7))
                     for r in selected]
            for y in range(prod(selected)*w):
                if 17 in digits and not y%17:
                    continue
                score,seek = 0,True
                for size,sq,ordinary in local:
                    if seek:
                        seek = y%size not in sq
                        score += int(seek)
                    else:
                        score += int(y%size not in ordinary)
                if score<=last:
                    expected.add(y)
        self.assertEqual(actual,{y:pow(2,y,1009) for y in expected})
        self.assertEqual(work['skipped_leading'],854)

    def test_local_preparation_preserves_the_direct_walk(self):
        for n in (2699549536116269,2605801920100037,3003646245373021):
            args = n,2**26,(11,7,5),(11,7)
            initial = control(*args)
            for levels in (((17,11,7),(7,),()),((11,),(11,),()),((7,17),(17,),())):
                work = control(*args,levels=levels)
                for k in ('outputs','walks','groups','gray_steps','setup_powers','power_products'):
                    self.assertEqual(work[k],initial[k])
        for bad in [((5,),(),()), ((7,),()), ((17,17),(),())]:
            with self.assertRaises(ValueError):
                control(*args,levels=bad)

    def test_applied_shift(self):
        fixture = Path(__file__).resolve().parents[1] / 'benchmarks' / 'tilted-lifted.json'
        case, = json.loads(fixture.read_text())
        factors,work,hits = replay(int(case['n']))
        self.assertEqual(list(map(str,factors)),case['factors'])
        for key in ('outputs','walks','power_products','words','baby_edges','baby_products',
                    'skipped_leading','babies','giants','order_gcds','pair_gcds'):
            self.assertEqual(work[key],case[key])
        self.assertEqual([hit for hit in hits if hit[-1]],
                         [(16,4,0,-1,-2148384948,7986,1012009092,49660561,True)])
        self.assertEqual(len(hits),5)
        self.assertEqual((7986%49,7986%17),(48,13))

    def test_price(self):
        total,report = certificate()
        self.assertLess(10000*total,9706*previous()[1])
        self.assertLess(10000*total,9565*report['previous'])
        self.assertEqual(report['babies']+report['giants'],total)
        self.assertLess(report['words'],2**397)
