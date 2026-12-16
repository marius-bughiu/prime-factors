import unittest

from experiments.tilted_lifted import certificate as lifted
from experiments.tilted_phases import certificate as previous
from experiments.tilted_prefix_dp import (
    PRIMES, SELECTED, _profiles, bounds, certificate, constants, example, exhaustive,
)


class TiltedPrefixDPTests(unittest.TestCase):
    def test_expanded_assignments(self):
        # Four choices at every prime, including separate assignments
        # to each coordinate. Try too many skips as well as no skips.
        primes = (5,7,11,13,19,23)
        for selected in ((),(7,19),(11,19,23),primes):
            for skips,orient in ((0,0),(2,1),(8,6)):
                self.assertEqual(exhaustive(primes,selected,len(selected),skips,orient),4**6)
        self.assertEqual(exhaustive(primes,(7,19),0,3,2),4**4)
        self.assertEqual(exhaustive(primes,(7,19),1,3,2),7*4**4)

    def test_failed_largest_does_not_spend_a_skip(self):
        profiles,_ = _profiles((5,7,11),(5,7,11),3,3,3)
        # With one failure and first failure at 11, the remaining
        # active set is {5,7}. Each first-component jump doubles.
        rows = [pairs for j,_,f,pairs in profiles if j==1 and f==1]
        self.assertEqual(len(rows),2)
        for pairs in rows:
            self.assertEqual(pairs[1][0],2*pairs[0][0])
            self.assertEqual(pairs[2][0],2*pairs[1][0])
            self.assertEqual(4*pairs[1][1],pairs[0][1])
            self.assertEqual(3*pairs[2][1],pairs[1][1])
            self.assertEqual(pairs[2],pairs[3])

    def test_fixed_plan_and_custom_parameters(self):
        before,old = lifted()
        prior = previous()[2]['tails']
        cost,report = certificate()
        self.assertEqual(report['babies'],old['babies'])
        self.assertLess(report['giants'],old['giants'])
        self.assertLess(9375*before,10000*cost)
        self.assertLess(10000*cost,9376*before)
        new = report['tails']
        self.assertTrue(all(u>=v for u,v in zip(new,new[1:])))
        self.assertEqual(new[13:],prior[13:])
        self.assertTrue(all(new[j]<prior[j] for j in range(3,13)))
        family,W = constants()
        self.assertEqual(bounds(dict(enumerate(prior)),family,W,
                                primes=list(reversed(PRIMES)), selected=SELECTED),new)
        # A larger error allowance must never produce a smaller count.
        relaxed = bounds(prior,[(Q,2*C) for Q,C in family],2*W)
        self.assertTrue(all(x<=y<=z for x,y,z in zip(new,relaxed,prior)))
        with self.assertRaises(ValueError):
            bounds(prior,[],W)
        with self.assertRaises(ValueError):
            bounds(prior,primes=PRIMES[1:])

    def test_replay_exact_failure_bin(self):
        factors,work,hits = example()
        self.assertEqual(factors,[50000047,53500061])
        self.assertEqual((work['rows_0'],work['rows_1'],work['outputs']),(20,10,30))
        self.assertEqual((work['order_gcds'],work['pair_gcds']),(18326,329000))
        self.assertEqual((work['babies'],work['giants'],work['walks']),(6580,50,16))
        self.assertEqual([hit for hit in hits if hit[-1]],
                         [(11,11,1,1,560637132,4061,1138501188,2675005564502867,True)])
        self.assertEqual(sum(not hit[-1] for hit in hits),2)
