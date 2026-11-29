import unittest

from experiments.negative_eight_tame_pair import euler_weight, ninth_bit_term, quarter_values, reduced_class_number


class NegativeEightTameTests(unittest.TestCase):
    def test_quarter_period_and_exceptional_midpoint(self):
        self.assertEqual(quarter_values(33), (5595126468736708, 2025654230869749320))
        self.assertEqual(euler_weight(2, 1), 1385)
        for n in (9, 33, 153):
            for a in range(1, n, 2):
                self.assertEqual(euler_weight(2*n, a) % 16, 9)
                self.assertEqual(euler_weight(4*n, a) % 32, 17)

    def test_halved_floor_sums_over_all_relevant_residues(self):
        for t, modulus, residues in ((512, 8, (3, 5)), (1024, 16, (7, 9))):
            indices = [j for j in range(1, t//2, 2) if j % modulus in residues]
            for m in range(1, 2*t, 2):
                inv = pow(m, -1, t)
                direct = sum((m*((j*inv) % t)-j)//t for j in indices) % 2
                expected = (m//2+m//8) % 2 if t == 512 else ninth_bit_term(m)
                self.assertEqual(direct, expected, (t, m))

    def test_two_floor_values_depend_only_on_factor_residues_modulo_sixteen(self):
        for p in range(1, 32, 2):
            for q in range(1, 32, 2):
                if p*q % 8 != 1:
                    continue
                low = ninth_bit_term(p) ^ ninth_bit_term(q) ^ ninth_bit_term(p*q)
                for a, b in ((p+16,q), (p,q+16)):
                    self.assertEqual(low, ninth_bit_term(a) ^ ninth_bit_term(b) ^ ninth_bit_term(a*b))
        self.assertEqual(reduced_class_number(-132), 4)
        self.assertEqual(reduced_class_number(-264), 8)


if __name__ == '__main__':
    unittest.main()
