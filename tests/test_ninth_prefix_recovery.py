import unittest

from experiments.ninth_prefix_query_counts import minimum_menu
from experiments.regulator_trace_controls import jacobi


def sites(k):
    low = {1, 2, 4, 5, 6}
    width = 64
    for _ in range(k):
        low = {2*j for j in low} | {1, width//8+1}
        width *= 2
    return width, sorted(low | {width//9+1})


class NinthPrefixRecoveryTests(unittest.TestCase):
    def test_minimum_menu_handles_overlapping_and_impossible_observations(self):
        self.assertEqual(minimum_menu(set()), [])
        self.assertEqual(minimum_menu({0b011, 0b110, 0b111}), [2])
        self.assertEqual(minimum_menu({0b001, 0b100, 0b101}), [1, 3])
        with self.assertRaises(ValueError):
            minimum_menu({0, 0b011})

    def test_sparse_menus_for_every_eligible_pair_up_to_width_512(self):
        for k in range(4):
            width, numerators = sites(k)
            self.assertLessEqual(len(numerators), 6+2*k)
            self.assertEqual(max(numerators), width//9+1)
            answers = {}
            for p in range(1, width, 2):
                for q in range(p, width, 8):
                    n = p*q
                    bits = tuple((j*n//width + j*p//width + j*q//width)%2 for j in numerators)
                    s = p+q
                    total = (s if s%8 == 2 else -s)%32
                    self.assertEqual(answers.setdefault((n%width,bits),total), total)

    def test_first_differing_actual_reading_at_denominator_256(self):
        words = []
        for p, q in ((257, 521), (3, 1283)):
            n = p*q
            self.assertEqual(n%256, 9)
            ends = {j*n//256: j for j in range(1,30)}
            word = signed = 0
            for i in range(1, max(ends)+1):
                signed += jacobi(i,n)
                if i in ends:
                    word |= (signed%2) << ends[i]
            words.append(word)
        self.assertEqual(words[0] ^ words[1], 1 << 29)
        self.assertEqual((257+521)%32, 10)
        self.assertEqual((-(3+1283))%32, 26)

    def test_same_menus_determine_six_and_seven_bits(self):
        for k in range(4):
            width, numerators = sites(k)
            for modulus in (64, 128):
                public = max(width, modulus)
                answers = {}
                for p in range(1, public, 2):
                    for q in range(p, public, 8):
                        n = p*q
                        bits = tuple((j*n//width + j*p//width + j*q//width)%2 for j in numerators)
                        total = p+q if (p+q)%8 == 2 else -p-q
                        observed = (n%public, bits)
                        self.assertEqual(answers.setdefault(observed, total%modulus), total%modulus)

    def test_width_64_requires_extra_product_bit_for_the_seventh_sum_bit(self):
        observations = []
        for n in (697, 3961):
            partial = [0]
            for i in range(1, n):
                partial.append(partial[-1] + jacobi(i, n))
            observations.append(tuple(partial[j*n//64]%2 for j in range(1, 64)))
        self.assertEqual(*observations)
        self.assertEqual(697%64, 3961%64)
        self.assertNotEqual(697%128, 3961%128)
        self.assertEqual(((17+41)%128, (17+233)%128), (58, 122))
