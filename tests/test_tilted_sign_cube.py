from itertools import combinations
from math import gcd, prod
import unittest

from experiments.tilted_sign_cube import public, examine, m, M, L, ps
from experiments.tilted_swap import PRIMES, SELECTED, LIMIT


class TiltedSignCube(unittest.TestCase):
    def test_orders_and_collisions_after_recovery(self):
        rows = public(772202781313)
        self.assertEqual(len(rows),30)
        for f,order,raw,post,hits in ((743881,6199,6199,6199,2),(1038073,43253,6179,6179,0)):
            o,r,t,counts = examine(rows,f)
            self.assertEqual((o,r,t),(order,raw,post))
            self.assertEqual((counts['rawHits'],counts['postHits']),(hits,0))

    def test_common_signs_keep_their_extra_digit(self):
        for n in (772202781313, 761111111111, 950000000003):
            self.assertEqual(gcd(n,12*m),1)
            for group in public(n).values():
                for (j,X,u,Y,a),(k,A,v,B,b) in combinations(group,2):
                    self.assertEqual(a,b)
                    self.assertLess(abs(X-A), L)
                    if u==v:
                        self.assertLess(abs(Y-B), L*M)
                    for r in ps:
                        if (j-k)%r:
                            continue
                        self.assertEqual((X-A)%(r*r),0)
                        if u==v and M%r==0 and a%r:
                            self.assertEqual((Y-B)%(r**3),0)

    def test_first_disallowed_odd_multiplicity(self):
        full = prod(PRIMES)
        period = prod(SELECTED)
        for primes,k in ((full,23),(full//311,12)):
            self.assertLess((primes**2)**(k+1),LIMIT**(2*k+1))
            self.assertGreaterEqual((primes**2)**k,LIMIT**(2*k-1))
        self.assertLess(24*2**54,2**59)
        self.assertLess((2**206)**4*(full**2*period)**5, (2**760)**9)
