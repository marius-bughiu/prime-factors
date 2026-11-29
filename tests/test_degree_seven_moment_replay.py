import unittest

from experiments.degree_seven_moment_replay import (
    MODULUS, branch_coefficients, carry_control, next_pair, pack_seeds, recurrence_coefficients, unpack_seeds,
)


class DegreeSevenMomentTests(unittest.TestCase):
    def test_grid_roots_on_both_signed_sequences(self):
        plus, minus = recurrence_coefficients(1), recurrence_coefficients(9)
        diagonal, cross = branch_coefficients(plus, minus)
        for root in range(7):
            x, y = 1 + 16 * root, 9 + 16 * root
            window = [((x**t + y**t) // 2 % MODULUS, (x**t - y**t) // 2 % MODULUS) for t in range(7)]
            expected = ((x**7 + y**7) // 2 % MODULUS, (x**7 - y**7) // 2 % MODULUS)
            self.assertEqual(next_pair(window, diagonal, cross), expected)

    def test_seed_word_uses_235_bits_with_no_implicit_top_digit(self):
        for word in (0, 1, 1 << 234, (1 << 235) - 1):
            self.assertEqual(pack_seeds(unpack_seeds(word)), (word, 235))
        with self.assertRaises(ValueError):
            unpack_seeds(1 << 235)

    def test_genuine_seed_requires_top_carry(self):
        word = int("23ec2babcb38d08c8005a6a0000000a48594a55276355ffef45c0000006", 16)
        seeds = unpack_seeds(word)
        self.assertEqual(seeds[1], (4294789552, 4294048808))
        control = carry_control(seeds, word)
        self.assertEqual(control["index"], 1)
        self.assertEqual(control["Bstar_mod_2_to_31"] - control["B_mod_2_to_31"], 1 << 30)
        self.assertEqual(control["uncorrected"], [2147305904, 2146565160])
