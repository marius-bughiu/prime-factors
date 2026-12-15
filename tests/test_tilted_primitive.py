from collections import Counter
from math import gcd
import unittest

from experiments.tilted_hexagon import direction
from experiments.tilted_orientation import certificate as previous, public_rows
from experiments.tilted_primitive import OPTIONS, certificate, estimate, example
from experiments.tilted_trace_sieve_counts import forecast, hexagon_spans


class TiltedPrimitive(unittest.TestCase):
    def test_primitive_and_even_class(self):
        for m in (5,7,11,35,55,77,385):
            for s in range(1,12*m,2):
                if gcd(s,12*m) != 1:
                    continue
                a,t,_ = direction(m,s)
                z,rem = divmod(t-s*a,12*m)
                self.assertEqual((rem,gcd(a,z)), (0,1))
                if a%2 == 0:
                    for n in range(1,24,2):
                        if (n*s+1)%12 == 0:
                            self.assertEqual((a+t*n)%24,12)

    def test_no_fixed_digits_in_selected_rows(self):
        primes = (11,7,5)
        m = 385
        seen = set()
        for n in (2296933,2119867,2582299,1583**2,2017**2):
            _,_,rows = public_rows(n,primes,2048,Counter(),hexagon=True)
            for (a,t,C),js in rows.items():
                d = gcd(a,m)
                self.assertEqual(C%d,0)
                u,v = a//d,t//d
                for r in primes:
                    if d%r:
                        continue
                    seen.add(r)
                    for j in js:
                        self.assertNotEqual((u*j*j-v*n)%r, 0)
                        self.assertEqual((C//d-u*j-v*n*pow(j,-1,r))%r,0)
        self.assertEqual(seen,set(primes))

    def test_nonfixed_bound_including_zero_coefficients(self):
        for r in (5,7,11,13,17,19):
            for u in range(r):
                for v in range(r):
                    ys = {(u*j+v*pow(j,-1,r))%r for j in range(1,r)
                          if (u*j*j-v)%r}
                    cap = r-1 if u*v==0 else (r-1)//2
                    self.assertLessEqual(len(ys),cap)

    def test_alternating_slice_weight(self):
        for b in (1,8,26):
            w = hexagon_spans(b)
            for R in range(1,10):
                K = 24*R
                for D in (1,5,7,11,35,77,385):
                    hits = range(1,K//D+1)
                    mass = sum((4 if x%2 else 2)*w[(b*D*x-1)//K] for x in hits)
                    self.assertLessEqual(b*D*mass,3*K*sum(w)+b*D*w[0])
        with self.assertRaises(ValueError):
            forecast(primitive=True)
        with self.assertRaises(ValueError):
            forecast(unordered=True,hexagon=True,parity=True)

    def test_budget_and_replay(self):
        blocks,total,report = certificate()
        self.assertEqual(len(blocks),15)
        self.assertLessEqual(report['records'],total)
        self.assertLess(20*total,19*previous(hexagon=True)[1])
        tails = [estimate(*x)['tails'] for x in OPTIONS]
        for j,t in enumerate(report['tails']):
            self.assertEqual(t,min(table[j] for table in tails))
            self.assertEqual(t,tails[0 if j<=10 else 1 if j==11 else 2][j])
        factors,work,hits = example()
        self.assertEqual(factors,[50500057,51600037])
        self.assertEqual((work['pairs'],work['quadratics']), (47460,2))
        self.assertEqual({row[-2] for row in hits},{279})
