import unittest
from collections import Counter
from math import isqrt

from experiments.wedge_parity_support import (
    geometric_prefixes, grouped_first_power, higher_powers, prime_table, support_prefixes,
    two_prime_bases, two_prime_mass, two_prime_prefixes,
)


class WedgeParitySupportTests(unittest.TestCase):
    def test_tables_and_axes(self):
        split, table, _ = prime_table(150)
        independently_prime = [n for n in range(2, 151) if all(n % d for d in range(2, isqrt(n)+1))]
        self.assertEqual(split, [n for n in independently_prime if n % 4 == 1])
        self.assertEqual(table, [sum(p <= n for p in split) for n in range(151)])
        first, higher = support_prefixes(150, split)
        wedge, _ = geometric_prefixes(150)
        self.assertEqual((first[25], higher[25], wedge[25]), (5, 1, 6))
        self.assertEqual((first[64]+higher[64], first[65]+higher[65]), (18, 18))
        self.assertEqual((wedge[64], wedge[65]), (18, 20))
        self.assertEqual((higher[124], higher[125]), (3, 4))
        self.assertEqual(higher_powers(125, split)[0], higher[125])

    def test_two_prime_bases_from_independent_factorizations(self):
        limit = 1105
        split, _, _ = prime_table(limit)
        bases, _ = two_prime_bases(limit, split)
        expected = []
        for n in range(1, limit+1):
            rest = n
            prime_factors = []
            for p in range(2, isqrt(n)+1):
                if rest % p == 0:
                    prime_factors.append(p)
                    while rest % p == 0:
                        rest //= p
            if rest > 1:
                prime_factors.append(rest)
            if len(prime_factors) == 2 and all(p % 4 == 1 for p in prime_factors):
                expected.append(n)
        self.assertEqual(bases, expected)
        points = two_prime_prefixes(limit, bases)
        for n in (0, 25, 64, 65, 130, 325, 437, 493, 1105):
            self.assertEqual(two_prime_mass(n, bases)[0], points[n])
        self.assertEqual(points[64:66], [0, 1])
        self.assertEqual(points[436:438], [19, 19])
        self.assertEqual(points[492:494], [23, 24])
        self.assertEqual(points[1104:1106], [70, 70])
        wedge, _ = geometric_prefixes(limit)
        first, higher = support_prefixes(limit, split)
        corrected_errors = [wedge[n]-first[n]-higher[n]-2*points[n] for n in range(limit+1)]
        self.assertEqual(corrected_errors, [0]*1105 + [4])

    def test_grouping_and_cancellation_for_arbitrary_oracle_answers(self):
        # Check the grouping independently of the arithmetic values of π₁.
        class Queries(dict):
            def __init__(self):
                super().__init__()
                self.reads = []

            def __getitem__(self, key):
                self.reads.append(key)
                return 3*key+1

        for d in (0, 4, 5, 20, 49, 50, 199, 4096):
            terms = Counter(d//(a*k*k) for a in (1, 2)
                            for k in range(1, isqrt(d//(5*a))+1))
            for modulus in (None, 2, 4):
                oracle = Queries()
                value, work = grouped_first_power(d, oracle, modulus)
                expected = sum(count*(3*n+1) for n, count in terms.items())
                self.assertEqual(value, expected if modulus is None else expected % modulus)
                self.assertCountEqual(oracle.reads, [n for n, count in terms.items() if modulus is None or count % modulus])
                self.assertEqual(work['prime_count_table_reads'], len(oracle.reads))
