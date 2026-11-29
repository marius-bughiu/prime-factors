import unittest

from experiments import modular_divisor_prefix as modular


class ModularDivisorPrefixTests(unittest.TestCase):
    def test_folded_modular_rows_include_each_diagonal_once(self):
        for degree in range(101):
            ordinary = sum(a * (degree//a - 1) for a in range(2, degree//2 + 1))
            for m in (1, 3, 7, 15):
                residue, work = modular.prefix_mod(degree, m)
                self.assertEqual(residue, ordinary % m)
                self.assertLessEqual(work['largest_reduced_accumulator_bits'], (m-1).bit_length())
                self.assertEqual(work['modular_products'], 2*work['rows'])

    def test_subtraction_wrap_and_even_lifts(self):
        row = modular.recover(32881, 8, 7)
        self.assertEqual(row['prefix_residues'], [5, 2])
        self.assertEqual(row['band'], [362, 389])
        self.assertEqual([s for s in range(362, 390) if s % 2 == 0 and s % 7 == 4], [368, 382])
        self.assertEqual(row['even_candidates_mod_m'], 2)
        self.assertEqual(row['lifted_sum'], 382)
        self.assertEqual(row['factors'], ['131', '251'])

    def test_ambiguous_or_inconsistent_readings(self):
        with self.assertRaisesRegex(ValueError, 'width'):
            modular.lift_sum(32881, 5, 0, 0, 8)
        with self.assertRaisesRegex(ValueError, 'miss'):
            modular.lift_sum(323, 31, 0, 0, 5)
        with self.assertRaisesRegex(ValueError, 'odd'):
            modular.prefix_mod(100, 8)
