"""Finite receipts for the tilted exceptional-row forecast."""
from math import gcd, prod
import unittest

from experiments.sieve_forecast import primes_through
from experiments.tilted_trace_sieve_counts import forecast, root_up


class TiltedTraceSieveCounts(unittest.TestCase):
    def test_rounding(self):
        for power in (2, 7):
            for a in range(100):
                for b in range(1, 25):
                    x = root_up(a, b, power)
                    self.assertLessEqual(a, b*x**power)
                    if x:
                        self.assertLess(b*(x-1)**power, a)

    def test_local_image(self):
        # Exhaust every reduced coefficient pair, including nonunits and zero.
        # Multiplication by a unit N permutes the possible second coefficients.
        for p in (5, 7, 11, 13, 17, 19, 23):
            inverses = [(j, pow(j, -1, p)) for j in range(1, p)]
            for u in range(p):
                for v in range(p):
                    images = {(u*j+v*k) % p for j,k in inverses}
                    cap = (p+1)//2+(p-3)//2*((u == 0)+(v == 0))
                    self.assertLessEqual(len(images), cap)

    def test_finite_forecast(self):
        plain = forecast(compress=False)
        merged = forecast()
        self.assertEqual(merged['m'], prod(primes_through(307)[2:]))
        self.assertEqual(gcd(merged['m'], 24), 1)
        self.assertLess(merged['m'], 2**406)
        for report in (plain, merged, forecast(293, 19, extra=1705)):
            self.assertLess(report['K'], report['m'])
            self.assertEqual(report['tails'][0], report['phi'])
            tails = list(report['tails'].values())
            self.assertEqual(sorted(tails, reverse=True), tails)
            P = 2**1024
            K, m, H = report['K'], report['m'], report['H']
            D, E = P-(707*P//1000), 12*m*P//(K+1)
            self.assertLess((K*D+E)**2, 4*K*P*24*m*m*(2*H-1))
        self.assertLess(merged['tails'][8], 2**390)
        self.assertLess(2**397, plain['tails'][8])
        self.assertLess(plain['tails'][8], 2**398)
        self.assertTrue(all(merged['tails'][j] <= plain['tails'][j] for j in merged['tails']))


if __name__ == '__main__':
    unittest.main()
