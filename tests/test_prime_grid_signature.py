import unittest

from experiments import prime_grid_signature as grid


class PrimeGridSignatureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.panels = grid.residue_panels()

    def test_equal_public_suffix_and_common_prime_class(self):
        for n, expected in ((905, [186, 326]), (1417, [122, 390])):
            with self.subTest(n=n):
                self.assertEqual(n % 512, 393)
                readings = [(a+b) % (1 << 26) for a, b in grid.reference(n)[:6]]
                self.assertEqual(grid.recover(n, readings, self.panels)['sum_candidates_mod512'], expected)

    def test_high_bits_of_six_inputs_are_irrelevant(self):
        readings = [f+g for f, g in grid.reference(33)[:6]]
        lifted = [v + (r-3)*(1 << 26) for r, v in enumerate(readings)]
        self.assertEqual(grid.recover(33, readings, self.panels), grid.recover(33, lifted, self.panels))
        with self.assertRaises(ValueError):
            grid.measured_bits(lifted[:5])
        lifted[0] += 1
        with self.assertRaises(ValueError):
            grid.measured_bits(lifted)

    def test_diagonal_retains_four_possible_endings(self):
        readings = [f+g for f, g in grid.reference(201)[:6]]
        result = grid.recover(201, readings, self.panels)
        self.assertEqual(result['factor_pairs_mod64'], [[3,3],[29,29],[35,35],[61,61]])
        self.assertEqual(result['sum_candidates_mod512'], [70,442])
