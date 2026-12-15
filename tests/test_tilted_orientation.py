from collections import Counter
from math import gcd, prod
import unittest

from experiments.tilted_orientation import certificate, control, public_rows, record_budget
from experiments.tilted_trace_schedule import budget, up
from experiments.tilted_trace_sieve_counts import forecast
from experiments.tilted_unordered import search


class TiltedOrientation(unittest.TestCase):
    def test_strict_prefix_is_disjoint_from_its_opposite(self):
        primes = (11, 7, 5)
        m = prod(primes)
        stride = 24*m*m
        for n in (2296933, 2119867, 2582299, 1583**2, 2017**2):
            _, _, full, _ = search(n, m, 2048, merge=False)
            L, H, retained = public_rows(n, primes, 2048, Counter())
            self.assertEqual(L, stride)
            original = {(a,t,C%L) for a,t,C,_ in full.values()}
            for (a,t,C), lanes in retained.items():
                for j in lanes:
                    self.assertEqual(full[j][:3], (a,t,C+L*(H-1)))
            for length in (1, 2, 3):
                prefix = primes[:length]
                B = prod(prefix)
                strict, bad, ties = set(), set(), set()
                for (a,t,C), lanes in retained.items():
                    key = (a,t,C%L)
                    for j in lanes:
                        k = n*pow(j,-1,m)%m
                        x, y = [tuple(z%p for p in prefix) for z in (j,k)]
                        self.assertLessEqual(x,y)
                        if gcd(a,B) != 1:
                            bad.add(key)
                        elif x == y:
                            ties.add(j)
                        else:
                            strict.add(key)
                negative = {(a,t,-C%L) for a,t,C in strict}
                self.assertTrue(strict.isdisjoint(negative))
                self.assertTrue(negative <= original)
                self.assertLessEqual(len(ties), 2**length*prod(p-1 for p in primes[length:]))
                self.assertLessEqual(2*len(retained),len(original)+len(bad)+2*len(ties))

    def test_prefix_prices_and_certificate(self):
        upper = record_budget(0)
        for k in (1,2,4,8):
            lower = record_budget(k)
            self.assertTrue(all(x <= y for x,y in zip(lower['tails'],upper['tails'])))
            self.assertLessEqual(lower['records'],upper['records'])
            upper = lower
        blocks, total, report = certificate()
        self.assertEqual(len(blocks),20)
        self.assertEqual(report['setup']['outputs'], report['tails'][0])
        self.assertLessEqual(report['records'],total)
        self.assertLess(10*total,budget()['old_records'])
        self.assertEqual(report['widths'][5],up(6284644,5))
        with self.assertRaises(ValueError):
            forecast(unordered=True,prefixes=62)
        with self.assertRaises(ValueError):
            forecast(clip=True)

    def test_true_row(self):
        factors, work, hits = control(9346999600093)
        self.assertEqual(factors,[2930093,3190001])
        self.assertEqual(work['outputs'],120)
        self.assertEqual(work['records'],108)
        self.assertEqual(work['pairs'],117*116)
        self.assertEqual(hits,[(83,61,390144756,[276],0,0,15,3190001)])


if __name__ == '__main__':
    unittest.main()
