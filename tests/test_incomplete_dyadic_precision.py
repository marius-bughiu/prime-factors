import unittest

from experiments.regulator_trace_controls import jacobi


class IncompleteDyadicPrecisionTests(unittest.TestCase):
    def test_matching_actual_prefixes_and_opposite_next_sum_bit(self):
        for h, expected_xor, left, right in ((5, 0, (41, 73), (89, 281)),
                                             (6, 8, (5, 13), (101, 173))):
            words = []
            for p, q in (left, right):
                n = p*q
                stops = {n//2**j: j for j in range(1,h)}
                total = word = 0
                for i in range(1, max(stops)+1):
                    total += jacobi(i,n)
                    if i in stops:
                        word |= (total%2) << stops[i]
                words.append(word)
                self.assertEqual((p^q)%2**h, expected_xor)
                self.assertEqual((p+q)%8, 2)
            self.assertEqual(left[0]*left[1]%512, right[0]*right[1]%512)
            self.assertEqual((sum(right)-sum(left))%512, 256)
            self.assertEqual(words[0], words[1])
