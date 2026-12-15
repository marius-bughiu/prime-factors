from math import prod
import unittest

from experiments.sieve_forecast import primes_through
from experiments.tilted_hexagon import parameters
from experiments.tilted_orbits import orbit_costs
from experiments.tilted_pivot_budget import certificate as previous
from experiments.tilted_swap import LIMIT, PRIMES, SELECTED, bounds, certificate, example, schedule
from experiments.tilted_trace_sieve_counts import forecast


class TiltedSwap(unittest.TestCase):
    def test_start_count_and_preflight(self):
        old = orbit_costs(primes_through(307)[2:])
        new = orbit_costs(PRIMES)
        self.assertEqual(len(PRIMES),60)
        self.assertEqual(len(SELECTED),56)
        self.assertEqual(new['m']*17*41,old['m']*311)
        self.assertEqual(new['units']*64,old['units']*31)
        self.assertLess(10000*new['outputs'],4844*(old['units']//2))
        self.assertEqual(new['digit_inverses'],8770)
        self.assertLess(1000*new['edges'],1004*new['outputs'])
        R,L,H = parameters(new['m'],2**1024)
        M = prod(SELECTED)
        self.assertLess(103*R*2**1024,50*L*(2*H-1))
        self.assertLessEqual(2*H+M-2,2248560*M)
        self.assertLess(2248560*M,LIMIT)
        self.assertGreater(2248560*M,7*2**409)
        self.assertEqual(4+2*len(PRIMES)+413,537)

    def test_reprice_all_tails(self):
        groups,total,report = certificate()
        self.assertEqual(len(groups),10)
        self.assertEqual(sum(report['cells']),prod(SELECTED))
        self.assertEqual(report['tails'], sorted(report['tails'],reverse=True))
        self.assertEqual(report['tails'][0],orbit_costs(PRIMES)['outputs'])
        self.assertLessEqual(report['records'],total)
        self.assertLess(1000*total,853*previous()[1])
        _,other,alt = schedule(*bounds((17,37)))
        self.assertLess(other,total)
        self.assertLess(report['tails'][0],alt['tails'][0])

    def test_cutoff_guards(self):
        for omit in ((),(17,),(17,17),(17,21),(17,311)):
            with self.assertRaises(ValueError):
                forecast(311, omit=omit, smooth=12, unordered=True, hexagon=True)
        with self.assertRaises(ValueError):
            forecast(307, omit=(17,41), smooth=12, unordered=True, hexagon=True)

    def test_small_counterpart(self):
        before,after = example()
        self.assertEqual(before[0],after[0])
        self.assertEqual([x[1]['outputs'] for x in (before,after)],[1448,964])
        self.assertEqual([x[1]['giants'] for x in (before,after)],[1472,1136])
        self.assertEqual([x[1]['babies'] for x in (before,after)],[203,391])
        self.assertEqual([x[1]['pairs'] for x in (before,after)],[298816,444176])
