import unittest
from collections import Counter
from math import prod

from experiments.regulator_trace_controls import jacobi
from scripts.factor import primes_through


class CenteredGridSignWitnessTests(unittest.TestCase):
    def test_exact_signed_terms_on_two_chosen_2048_bit_products(self):
        scale = 3**329 * prod(p for p in primes_through(319) if p >= 7)
        pairs = [
            (18530518500771127837180, 27795777751156691685068),
            (20383570350848240529010, 25942725901079578840738),
        ]
        observations = []
        ordinary_bytes = []
        for x, y in pairs:
            p, q = scale * x + 1, scale * y + 1
            n = p * q
            self.assertEqual((p.bit_length(), q.bit_length(), n.bit_length()), (1024, 1024, 2048))
            parities = tuple((j*n//64 - j*p//64 - j*q//64) % 2 for j in range(64))
            terms = tuple(jacobi(j*n//64 + shift, n)
                          for j in range(64) for shift in range(-4, 5))
            observations.append((n % 256, parities, terms))
            ordinary_bytes.append((p + q) % 256)
        self.assertEqual(observations[0], observations[1])
        public, parities, terms = observations[0]
        self.assertEqual(public, 89)
        self.assertEqual(sum(parities), 32)
        self.assertEqual(Counter(terms), {-1: 96, 0: 1, 1: 479})
        self.assertEqual(ordinary_bytes, [138, 118])
