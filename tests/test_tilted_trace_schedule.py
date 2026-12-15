import unittest
from itertools import combinations_with_replacement
from math import gcd, prod

from experiments.tilted_trace_schedule import (
    best_schedule, budget, control, costs, factor_control, unit_lanes,
)


class TiltedScheduleTests(unittest.TestCase):
    def test_crt_units_and_lifted_inverses(self):
        for primes in ([5], [5,7], [5,7,11,13]):
            m = prod(primes)
            lanes = list(unit_lanes(primes))
            self.assertEqual(len(lanes), prod(p-1 for p in primes))
            self.assertEqual(dict(lanes), {j:pow(j,-1,m*m)
                                           for j in range(m) if gcd(j,m)==1})

    def test_full_periods_and_fallback(self):
        self.assertEqual(control(), dict(period=5005,periods=29,positions=145145,
                                          table_size=87472,admissible_cases=582146,
                                          brute_force_best=5141))
        got = factor_control(2740546749803)
        self.assertEqual(got['factors'], [1468079,1866757])
        self.assertEqual(got['matches'], [(5,5,13822380,10,1,2,2740546749803)])
        self.assertEqual((got['babies'],got['giants'],got['pair_gcds']), (141,24,3384))

    def test_optimizer_with_ties_and_empty_levels(self):
        for T in (1,2,3,7,8,9,10,15):
            for counts,tails in (([5,0,9],[7,7,0]), ([4,8,2],[5,4,1]),
                                 ([9,3,1],[9,9,9]), ([1,1,1],[0,0,0])):
                best = best_schedule(T,counts,tails)
                exhaustive = min(sum(costs(T,counts,tails,c))
                                 for c in combinations_with_replacement(range(1,T+1),3))
                self.assertEqual(best['records'],exhaustive)

    def test_2048_costs(self):
        direct = budget(compress=False)
        merged = budget()
        self.assertEqual(merged['periods'],2410320)
        self.assertEqual(merged['chunks'][:9],[1,1,1,1,1,1,5,28,165])
        self.assertLess(merged['records']*1000,159*merged['old_records'])
        self.assertLess(merged['records'],2**405)
        self.assertLess(direct['records'],2**406)
        self.assertLess(merged['padded_span'],merged['order_limit'])
        self.assertLess(merged['preselection_positions'],2**215)
        self.assertEqual(merged['strip_probes'],241200)
        self.assertEqual(merged['sum_checks'],2**397)
