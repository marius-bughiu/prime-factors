import unittest
from itertools import product
from math import gcd

from experiments import ramified_sum_residue as ramified


class RamifiedSumResidueTests(unittest.TestCase):
    def test_signed_lift_and_no_gain(self):
        for signed in (-116, -11, 94, 199):
            self.assertEqual(ramified.decode(22879, 105, signed), (15, 304))
        self.assertEqual(ramified.decode(2098637, 15, -12), (1, 3))

    def test_complete_bruteforce_support_without_inverses(self):
        for m in (3, 5, 15):
            square = m*m
            units = [x for x in range(square) if gcd(x, square) == 1]
            brute = {n: set() for n in units}
            for x, y in product(units, repeat=2):
                brute[x*y % square].add((x+y) % square)
            table, work = ramified.unit_support_table(m)
            self.assertEqual(table, brute)
            self.assertEqual(work['ordered_unit_pairs'], len(units)**2)
            for n, support in brute.items():
                for residue in {v % m for v in support}:
                    gain, lifted = ramified.decode(n, m, residue)
                    self.assertEqual(set(range(lifted, square, gain*m)),
                                     {v for v in support if v % m == residue})

    def test_measured_readings_against_literal_proper_divisors(self):
        # The row formula and the actual divisor enumeration order differ.
        n = 13*17
        for m in (15, 35):
            readings, work = ramified.read_prefixes(n, m)
            exact = sum(a for k in range(2, n) for a in range(2, k) if k % a == 0)
            self.assertEqual(readings, [exact % m, (exact+13+17) % m])
            self.assertEqual(work['prefix_evaluations'], 2)
            self.assertEqual(work['row_quotients'], 26)

    def test_ambiguous_and_resolved_controls(self):
        m = 15
        table, _ = ramified.unit_support_table(m)
        controls = ((2097299, [1, 7], [3036], 1), (2098637, [4, 7], [2898, 2958, 3018], 2))
        for n, expected, sums, rank in controls:
            readings, _ = ramified.read_prefixes(n, m)
            self.assertEqual(readings, expected)
            _, _, _, _, stages = ramified.candidate_sets(n, 11, m, readings, table[n % 225])
            self.assertEqual(stages['lifted_elementary'], sums)
            self.assertEqual(ramified.stopping_point(n, sums)[1], rank)
            self.assertTrue(set(sums).issubset(stages['public_oracle']))
        with self.assertRaisesRegex(AssertionError, 'exhaustive support'):
            ramified.candidate_sets(2097299, 11, m, [0, 1], table[2097299 % 225])

    def test_adaptive_control_classes_and_actual_readings(self):
        expected = {
            (1, 1): (2332810189, 507, [484, 374], 97234),
            (1, 2): (3612592637, 511, [72, 118], 120642),
            (3, 1): (3380437747, 255, [199, 212], 116548),
            (3, 2): (3981917279, 253, [20, 13], 126240),
        }
        rows = ramified.adaptive_controls()['rows']
        self.assertEqual(len(rows), 4)
        for row in rows:
            key = row['product_mod4'], row['product_mod3']
            actual = int(row['n']), row['modulus'], row['adaptive_readings'], row['sum']
            self.assertEqual(actual, expected.pop(key))
            self.assertEqual(row['candidates'], 24 if key[0] == 3 else 12)
            self.assertEqual(row['candidates_after_dyadic'], 3)
            self.assertEqual(row['candidates_after_ternary'], 1)
            self.assertLessEqual(row['gate_tests_to_first'], row['candidates'])
        self.assertFalse(expected)

    def test_positive_ternary_sign_and_impossible_reading(self):
        # First draw with both primes 1 mod 3 and a full-width product, sample 12.
        n = 2992120429
        m = ramified.adaptive_modulus(n)
        readings, _ = ramified.read_prefixes(n, m)
        s = ramified.adaptive_search(n, readings)['sum']
        self.assertEqual(s, 53017 + 56437)
        self.assertEqual((s % 3, s % 9), (2, (n+1) % 9))
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            ramified.adaptive_search(n, [0, 0])

    def test_small_census_keeps_ambiguous_inputs_and_confirmation_work(self):
        result = ramified.study(bits=7, m=15)
        size = result['population']['products']
        self.assertGreater(size, 0)
        self.assertEqual(result['complete_ring_checks'], size)
        self.assertEqual(result['work']['prefix_evaluations'], 2*size)
        for stage in result['totals'].values():
            self.assertEqual(stage['singleton_before_square'] + stage['ambiguous_before_square'], size)
            self.assertGreaterEqual(stage['square_tests_to_split'], size)


if __name__ == '__main__':
    unittest.main()
