import unittest

from experiments.regulator_trace_controls import jacobi


class DyadicDifferenceSharpnessTests(unittest.TestCase):
    def test_identical_observations_for_two_actual_prime_products(self):
        words = []
        for p, q, total in ((41, 7681, 42), (137, 673, 298)):
            n = p*q
            self.assertEqual((n%512, (p^q)%512, (p+q)%512), (41,40,total))
            endpoints = {n // 2**j: j for j in range(1,9)}
            word = signed = 0
            for t in range(1, max(endpoints)+1):
                signed += jacobi(t, n)
                if t in endpoints:
                    word |= (signed % 2) << endpoints[t]
            words.append(word)
        self.assertEqual(words[0], words[1])

    def test_every_position_pair_in_a_bounded_panel(self):
        for a in range(3, 9):
            for b in range(a+1, 12):
                A, B = 2**a, 2**b
                P, X = A*B, A+B
                t = 1
                for k in range(1, 13):
                    modulus = P*2**k
                    shift = P//2*t
                    r, s = 1+A+shift, 1+B+shift
                    self.assertEqual((r*s)%modulus, 1+X)
                    self.assertEqual(r^s, X)
                    self.assertEqual((r+s)%(2*P), 2+X+P)
                    if (r*s-1-X)//modulus % 2:
                        t += 2**k
