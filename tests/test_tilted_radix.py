from collections import Counter
from fractions import Fraction
from math import ceil, gcd
import unittest

from experiments.tilted_hexagon import direction
from experiments.tilted_radix import certificate, example
from experiments.tilted_swap import certificate as previous
from experiments.tilted_trace_sieve_counts import family_factors, forecast, hexagon_spans


class TiltedRadix(unittest.TestCase):
    def test_signed_primitive_directions(self):
        seen = set()
        negative = False
        for m in (5, 35, 385, 1001):
            for s in range(1, 12*m, 2):
                if gcd(s, 12*m) != 1:
                    continue
                n = (-pow(s, -1, 12*m)) % (12*m)
                a, t, _ = direction(m, s)
                z, rem = divmod(t-s*a, 12*m)
                self.assertEqual((rem, gcd(a, z)), (0, 1))
                d = gcd(a, m)
                self.assertEqual(gcd(t, m), d)
                x, y = a//d, t//d
                g = gcd(x, 6)
                seen.add(g)
                negative |= t < 0
                w, rem = divmod(x+n*y, 12)
                self.assertEqual((rem, gcd(w, g), y % g), (0, 1, 0))
                self.assertEqual((x//g+n*(y//g)) % 12, 12//g*(w % g))
        self.assertEqual(seen, {1, 2, 3, 6})
        self.assertTrue(negative)

    def test_labels_and_prefixes(self):
        counts = Counter()
        for g in (1, 2, 3, 6):
            labels = [(u, k) for u in range(12) if gcd(g*u, 6) == g
                      for k in range(g) if gcd(g, k) == 1]
            self.assertEqual(len(labels), 4*g)
            for u, k in labels:
                for a in (1, 5, 7, 11):
                    for b in (1, 5, 7, 11):
                        self.assertEqual(sum((a*u+b*v) % 12 == 12//g*k for v in range(12)), 1)
        for n in range(1, 121):
            counts[gcd(n, 6)] += 1
            for g, rate, excess in ((1, 2, 4), (2, 2, 4), (3, 1, 3), (6, 1, 0)):
                self.assertLessEqual(6*counts[g], rate*n+excess)
            self.assertEqual(counts[1]+counts[2]+2*(counts[3]+counts[6]), n+n//3)

    def test_endpoint_and_guards(self):
        for b, h in ((1, 1), (7, 5), (26, 12)):
            R = 101
            Y = Fraction(R*hexagon_spans(b)[0], 63*b)
            self.assertEqual(family_factors(24*R, R, b, h, 1)[3],
                             ceil((32*R+Y/9)*(h+1)**2/h**2))
        options = dict(smooth=12, unordered=True, hexagon=True, primitive=True,
                       tight=True, clip=True, families=True)
        for bad in (dict(primitive=False), dict(parity=True), dict(clip=False),
                    dict(smooth=0), dict(tight=False), dict(compress=False)):
            with self.assertRaises(ValueError):
                forecast(**(options | bad))

    def test_thresholds(self):
        groups, total, report = certificate()
        _, old, before = previous()
        self.assertEqual(len(groups), 10)
        self.assertEqual(report['cells'], before['cells'])
        self.assertLessEqual(report['records'], total)
        self.assertLess(1000*total, 987*old)
        self.assertEqual(report['tails'], sorted(report['tails'], reverse=True))
        self.assertEqual([j for j, t in enumerate(report['tails']) if t < before['tails'][j]],
                         list(range(4, 12)))

    def test_example(self):
        factors, work, hits = example()
        self.assertEqual(factors, [50500001, 51600167])
        self.assertEqual(hits[0][:2], (96, 108))
        self.assertEqual([work[k] for k in ('outputs', 'records', 'babies', 'giants',
                                            'order_gcds', 'pairs')],
                         [120, 108, 291, 116, 462, 33756])
