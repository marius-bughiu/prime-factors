from math import gcd
import unittest

from experiments.tilted_hexagon import direction, parameters, radius
from experiments.tilted_orientation import certificate, control
from experiments.tilted_trace_sieve_counts import forecast, hexagon_spans


class TiltedHexagon(unittest.TestCase):
    def test_gauss_directions(self):
        for m in range(1, 45):
            R = radius(m)
            self.assertLess(16*(R-1)**2, 3*m)
            self.assertLessEqual(3*m, 16*R**2)
            for s in range(1, 12*m, 2):
                a, t, steps = direction(m, s)
                self.assertGreater(a, 0)
                self.assertEqual((t-s*a)%(12*m), 0)
                self.assertLessEqual(abs(a-t), 4*R)
                self.assertLessEqual(abs(a+t)+8*abs(a-t), 48*R)
                self.assertLessEqual(steps, (65*(6*m)**2).bit_length()+1)
                if gcd(s,12*m) == 1:
                    self.assertNotEqual(t, 0)
                    self.assertEqual(gcd(a,m),gcd(t,m))
        self.assertEqual(direction(521,691), (145,163,2))
        with self.assertRaises(ValueError):
            direction(5, 2)
        with self.assertRaises(ValueError):
            radius(0)

    def test_slice_enclosure_and_weighted_count(self):
        for b in (1, 3, 11, 28):
            spans = hexagon_spans(b)
            self.assertEqual(spans, sorted(spans, reverse=True))
            for R in range(1, 6):
                K = 24*R
                for d in range(-2*R, 2*R+1):
                    edge = K-8*abs(d)
                    for c in range(-edge, edge+1):
                        a, t = c+d, c-d
                        if a <= 0:
                            continue
                        i = (b*a-1)//K
                        low = R*(1512*i-min(252*b,432*(b-i)))
                        self.assertLessEqual(low, 63*b*t)
                        self.assertLessEqual(63*b*t, low+R*spans[i])
                for D in (1, 5, 7, 11, 13, 35, 91):
                    mass = sum(spans[(b*a-1)//K] for a in range(D, K+1, D))
                    self.assertLessEqual(b*D*mass, K*sum(spans))
        self.assertEqual(sum(hexagon_spans(28)), 305712)

    def test_product_only_replay(self):
        factors, work, hits = control(2605826160100517, P=2**26, hexagon=True)
        self.assertEqual(factors, [50500001,51600517])
        self.assertEqual(hits, [(89,83,7947957096,[122],0,0,235,51600517)])
        self.assertEqual([work[k] for k in ('outputs','records','directions','gauss_steps')],
                         [120,100,30,127])
        self.assertEqual((work['babies'],work['giants'],work['pairs']), (339,120,40680))
        self.assertEqual(work['order_gcds'], 462)
        # Both the half sum of the weights and the weighted sum are negative.
        factors, _, hits = control(173153, P=512, hexagon=True)
        self.assertEqual(factors,[347,499])
        self.assertIn((6,-18,-3252,[114],0,0,0,499), hits)
        self.assertEqual(6*499-18*347, -3252)
        with self.assertRaises(ValueError):
            control(173153, P=-512, hexagon=True)
        with self.assertRaises(ValueError):
            control(173153, P=512, selected=(11,11), hexagon=True)

    def test_large_parameters(self):
        blocks, total, report = certificate(hexagon=True)
        self.assertEqual(len(blocks), 21)
        self.assertLessEqual(report['records'], total)
        self.assertEqual(report['periods'], 5083610)
        self.assertEqual(report['setup']['outputs'], report['tails'][0])
        self.assertLess(1000*total, 951*certificate()[1])
        m = report['setup']['m']
        R, L, H = parameters(m, 2**1024)
        self.assertLess(6*m, R*(32*R+2))
        self.assertLess(103*R*2**1024, 50*L*(2*H-1))
        with self.assertRaises(ValueError):
            forecast(hexagon=True)
