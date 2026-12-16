from math import gcd
import unittest

from experiments.tilted_direct import control as direct
from experiments.tilted_direct_shift import control as shifted
from experiments.tilted_extent import BANDS, P, certificate, choose, example, grid
from experiments.tilted_hexagon import direction, extent, parameters, radius
from experiments.tilted_phases import certificate as reference
from experiments.tilted_trace_sieve_counts import forecast


class TiltedExtent(unittest.TestCase):
    def test_thresholds(self):
        for k, r in BANDS:
            n = P*P-P*P//(2*k)
            self.assertEqual(choose(n), (k, r))
            self.assertEqual(choose(n-1)[0], k//2)
            with self.assertRaises(ValueError):
                extent(385, P, n-1, k)
        for n in (P*P, P*P//2-1, -1):
            with self.assertRaises(ValueError):
                choose(n)
        with self.assertRaises(ValueError):
            forecast(stretch=2)
        with self.assertRaises(ValueError):
            direction(385, 1, stretch=0)

    def test_both_orders_and_all_small_products(self):
        m, cap = 35, 128
        for p in range(cap//2, cap, 2):
            for q in range(cap//2, cap, 2):
                n = p*q
                if 2*n < cap*cap:
                    continue
                for k in {1, choose(n, cap)[0]}:
                    R, L, H = extent(m, cap, n, k)
                    self.assertLessEqual(H, parameters(m, cap)[2])
                    for c, d in ((24*R, 0), (8*R, 2*R//k), (1, 2*R//k)):
                        for t in (d, -d):
                            a, b = c+t, c-t
                            if a <= 0:
                                continue
                            loss = max(a*n+b*cap*cap, a*cap*cap+b*n)-cap*(a*p+b*q)
                            self.assertGreaterEqual(loss, 0)
                            self.assertLessEqual(25*k*loss, 103*R*(cap*cap-n))
                            self.assertLess(loss, cap*L*(2*H-1))

    def test_scaled_lattice(self):
        for m in (5, 35, 187):
            for k in (1, 2, 4, 8, 16, 32, 64):
                R = radius(k*m)
                for s in range(1, 12*m, 2):
                    a, t, steps = direction(m, s, stretch=k)
                    z, rem = divmod(t-s*a, 12*m)
                    self.assertEqual((rem, gcd(a, z)), (0, 1))
                    self.assertLessEqual(k*abs(a-t), 4*R)
                    self.assertLessEqual(abs(a+t)+8*k*abs(a-t), 48*R)
                    self.assertLessEqual(steps, ((1+64*k*k)*(6*m)**2).bit_length()+1)

    def test_actual_search_and_direct_generation(self):
        runs = example()
        self.assertEqual([2*g[2]-1 for g, _, _ in runs], [989, 207, 105])
        self.assertEqual([w['pairs'] for _, w, _ in runs], [73760, 34560, 21200])
        for k in (1, 2, 4):
            args = 4032004321001147, 2**26, (17, 11)
            _, records = direct(*args, stretch=k)
            checks = shifted(*args, args[-1], stretch=k)
            self.assertEqual(records['outputs'], checks['outputs'])

    def test_sample(self):
        outcomes, scales, totals = grid()
        self.assertEqual(outcomes[True, True, True], 64)
        self.assertEqual(sum(scales.values()), 64)
        self.assertEqual(outcomes['more vs fixed weights'], 8)
        self.assertEqual([w['pairs'] for w in totals], [5332848, 3096640, 2970528])
        self.assertEqual([w['order_gcds'] for w in totals], [83776, 47872, 44880])

    def test_adaptive_costs(self):
        baseline = reference()[1]
        previous = baseline
        for k, r in BANDS:
            _, total, data = certificate(k, r)
            self.assertLessEqual(data['records'], total)
            self.assertLess(total, previous)
            self.assertLess(100*total, 73*baseline)
            self.assertLess(data['periods']*data['period'], 2**413)
            self.assertLessEqual(data['divisions'], 827)
            previous = total
