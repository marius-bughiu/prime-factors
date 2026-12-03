"""A gcd formula with independent recurrence and splitting-type censuses."""
import math
import unittest
from collections import Counter

from tests.test_cubic_discriminant import splitting
from tests.test_cubic_coefficient_population import count_at, moment


def by_gcd(p, q):
    m = p-1
    g = math.gcd(m, q-1)
    c = math.gcd(3, m)
    phi3 = p*p+p+1
    split = (g*g + 3*math.gcd(m, q*q-1) + 2*math.gcd(m, q*q+q+1) - 6*g)//6
    mixed = (math.gcd(p*p-1, q-1) + math.gcd(p*p-1, q-p) - 2*g)//2
    irreducible = sum(math.gcd(phi3, e)-math.gcd(c, e)
                      for e in (q-1, q-p, p+q+1))//3
    return split, mixed, irreducible, g


class CubicGcdFormulaTests(unittest.TestCase):
    def test_partition_of_actual_local_rows(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23):
            for q in (29, 31, 37, 41):
                counts = Counter()
                for r in range(p):
                    for s in range(p):
                        if moment(r, s, q, p) == r and moment(s, r, q, p) == s:
                            counts[splitting(p, r, s)] += 1
                self.assertEqual(by_gcd(p, q),
                                 tuple(counts[k] for k in ("split", "mixed", "irreducible", "singular")))

    def test_full_product_readings_and_bigger_controls(self):
        for p, q in ((3, 5), (5, 7), (7, 11), (7, 13)):
            counts = by_gcd(p, q)
            _, all_hits, regular_hits = count_at(p*q, p*q)
            self.assertEqual((all_hits, regular_hits), (sum(counts)**2, sum(counts[:3])**2))
        self.assertEqual(by_gcd(113, 137), (13, 8, 0, 8))
        self.assertEqual(by_gcd(157, 211), (19, 0, 0, 6))
