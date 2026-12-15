import unittest
from collections import Counter
from math import gcd

from experiments.tilted_orbits import control, factor_control, full_size, orbit_costs, orbit_lanes


class TiltedOrbitTests(unittest.TestCase):
    def test_every_unit_target_and_carry_count(self):
        ps = [5,7,11]
        bounds = orbit_costs(ps)
        counts = [control(n,ps) for n in range(1,386) if gcd(n,385) == 1]
        self.assertEqual(len(counts),240)
        self.assertEqual({(c['fixed'],c['outputs']) for c in counts}, {(0,120),(8,124)})
        for key in ('outputs','edges','additions','leaf_reductions'):
            self.assertEqual(max(c[key] for c in counts), bounds[key])
        self.assertEqual(control(1,[5,7,11,13])['fixed'],16)

    def test_fixed_pair_and_swapped_representative(self):
        self.assertEqual(control(1013*1783,[5,7,11])['fixed'],8)
        rows = {j:(J,B) for j,J,B in orbit_lanes(2296933,[7,5,11],Counter())}
        self.assertEqual(rows[43],(137103,2892))
        self.assertNotIn(296,rows)
        result = factor_control(2296933)
        self.assertEqual(result['factors'],[1451,1583])
        self.assertEqual(result['traces'],[(324,115,125,476460),(43,61,83,216996)])
        self.assertEqual((result['edges'],result['directions'],result['cf_steps']),(150,30,198))

    def test_large_bound_and_capped_walk(self):
        counts, work = full_size()
        self.assertEqual((work['outputs'],work['edges'],work['fixed']), (128,219,8))
        self.assertLess(500*counts['edges'],251*counts['units'])
        self.assertLess(counts['outputs'],2**403)

    def test_invalid_inputs(self):
        for ps in ([], [2,3], [3,3], [5,9]):
            with self.assertRaises(ValueError):
                list(orbit_lanes(1,ps,Counter()))
        with self.assertRaises(ValueError):
            list(orbit_lanes(5,[5,7],Counter()))
