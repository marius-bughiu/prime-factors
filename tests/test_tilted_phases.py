from fractions import Fraction
from math import gcd, prod
import unittest

from experiments.tilted_phases import certificate, check_twists, example
from experiments.tilted_radix import certificate as previous
from experiments.tilted_trace_sieve_counts import family_factors, forecast


def allowed(g, z):
    if g == 1:
        return z % 2 == 0
    if g == 2:
        return z % 4 == 2
    if g == 3:
        return z % 6 in (2, 4)
    return z % 6 in (1, 5)


class TiltedPhases(unittest.TestCase):
    def test_signed_masks(self):
        for g, step, count in ((1, 6, 2), (2, 6, 2), (3, 6, 1), (6, 12, 2)):
            classes = [x for x in range(step) if gcd(x, 6) == g]
            self.assertEqual(len(classes), count)
            for x in classes:
                for a in (-7, 5, 11):
                    for b in (-11, -1, 7):
                        y = -a*x*pow(b, -1, step) % step
                        for i in range(-6, 7):
                            for j in range(-6, 7):
                                value = a*(x+step*i)+b*(y+step*j)
                                q, r = divmod(value, 12)
                                self.assertEqual(allowed(g, value//step), r == 0 and gcd(q, g) == 1)

    def test_twisted_boxes(self):
        self.assertEqual(check_twists(), 672)

    def test_masked_rectangles(self):
        # Direct counts of the original unsmoothed nonnegative product
        # on rectangles that cross zero and more than a full period.
        h = 3
        for g, step, main, error in ((1, 6, Fraction(1, 2), 1),
                                     (2, 6, Fraction(1, 4), 1),
                                     (3, 6, Fraction(1, 3), Fraction(3, 2)),
                                     (6, 12, Fraction(1, 3), Fraction(3, 2))):
            for primes in ((), (5,), (7,), (5, 7)):
                for U, V in ((0, 7), (17, 15), (33, 72), (84, 19)):
                    total = 0
                    for i in range(U):
                        x = g+step*(i-U//2)
                        for j in range(V):
                            y = -g+step*(j-V//2)
                            if allowed(g, (x+13*y)//step):
                                total += prod({0: 1, 1: 2}.get(pow(13*x*y, (p-1)//2, p), 0)
                                              for p in primes)
                    bound = (main*Fraction((h+1)**2, h*h)*U*V
                             + error*(h+1)*prod(1+p for p in primes))
                    self.assertLessEqual(total, bound)

    def test_domain_and_main_terms(self):
        base = family_factors(2400, 100, 30, 15, 17)
        new = family_factors(2400, 100, 30, 15, 17, phases=True)
        self.assertEqual((base[0], base[3]), (new[0], new[3]))
        self.assertLess(new[1], base[1])
        self.assertLess(new[2], base[2])
        with self.assertRaises(ValueError):
            forecast(phases=True)
        with self.assertRaises(ValueError):
            forecast(primitive=True, hexagon=True, unordered=True, smooth=2, tight=True,
                     clip=True, families=True, phases=True)

    def test_budget(self):
        groups, total, report = certificate()
        _, old, before = previous()
        self.assertEqual(len(groups), 10)
        self.assertEqual(report['cells'], before['cells'])
        self.assertLessEqual(report['records'], total)
        self.assertLess(1000*total, 965*old)
        self.assertEqual(report['tails'], sorted(report['tails'], reverse=True))
        self.assertEqual([j for j, t in enumerate(report['tails']) if t < before['tails'][j]],
                         list(range(4, 13)))

    def test_small_search(self):
        factors, work, hits = example()
        self.assertEqual(factors, [50500001, 51600061])
        self.assertEqual(hits[0][:2], (57, 87))
        self.assertEqual([work[k] for k in ('outputs', 'records', 'babies', 'giants',
                                            'order_gcds', 'pairs')],
                         [120, 106, 291, 124, 462, 36084])
