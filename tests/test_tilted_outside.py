import json
from pathlib import Path
import unittest

from experiments.tilted_direct_shift import control
from experiments.tilted_outside import certificate, check_table, replay
from experiments.tilted_phases import certificate as previous


class TiltedOutsideTests(unittest.TestCase):
    def test_all_coefficients_including_zero(self):
        for r in (5,7,17,41):
            self.assertEqual(check_table(r), r*r*(r-1))

    def test_fixed_digit_during_each_walk(self):
        for n in (2675009059502771,3003646245373021,2605801920100037):
            args = n,2**26,(11,7,5),(11,7)
            before = control(*args)
            for outside in ((17,),(41,),(17,41)):
                after = control(*args,outside=outside)
                for k in ('outputs','groups','walks','gray_steps','setup_powers','power_products'):
                    self.assertEqual(before[k],after[k])
                self.assertEqual(after['outside_lookups'],after['groups']*len(outside))
        for bad in ((7,), (3,), (17,17), (25,)):
            with self.assertRaises(ValueError):
                control(2675009059502771,2**26,(7,5),(7,),outside=bad)

    def test_zero_before_translation(self):
        fixture = Path(__file__).resolve().parents[1] / 'benchmarks' / 'tilted-outside.json'
        case, = json.loads(fixture.read_text())
        n = int(case['n'])
        f0,w0,h0 = replay(n,())
        f1,w1,h1 = replay(n)
        self.assertEqual(f0,f1)
        self.assertEqual(list(map(str,f1)),case['factors'])
        self.assertEqual(h0,[(35,35,1,3329123700,9979,3622506300,n,True)])
        self.assertEqual(h1,[(35,35,1,3328917900,9986,3622506300,n,True)])
        self.assertEqual((h0[0][4]%17,h1[0][4]%17),(0,7))
        for key in ('groups','walks','outputs','outside_visits','outside_lookups',
                    'power_products','order_gcds','babies','giants','pair_gcds'):
            self.assertEqual(w1[key],case[key])
        self.assertEqual((w0['order_gcds'],w0['pair_gcds']),(14119,127890))

    def test_cheaper_padded_tables(self):
        _,prior,old = previous()
        groups,total,new = certificate()
        self.assertEqual((len(groups),new['periods']),(8,132270))
        self.assertEqual(new['tails'],old['tails'])
        self.assertEqual(new['cells'],[16*x for x in old['cells']])
        self.assertEqual(new['period'],17*old['period'])
        self.assertLess(10000*total,9855*prior)
        with self.assertRaises(ValueError):
            certificate((19,))
