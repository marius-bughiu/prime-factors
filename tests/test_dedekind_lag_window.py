"""Count mixed lags by modular inverses and verify a witness using the actual score."""

from itertools import accumulate
from math import gcd, isqrt
import unittest

from test_dedekind_lag_counts import direct_lags, score_numerator


def inverse_gap_witnesses(p, q):
    # Each y has a unique difference h with y(y+h)=1 in the opposite field.
    step_inverse = pow(p, -1, q)
    return {((pow(y, -1, q)-y)*step_inverse) % q: y for y in range(1, q)}


class DedekindLagWindowTests(unittest.TestCase):
    def test_inverse_gaps_agree_with_every_fractional_score_on_small_examples(self):
        for p, q in ((5, 7), (7, 13), (11, 19), (23, 31)):
            hits, _ = direct_lags(p*q)
            for prime, other in ((p, q), (q, p)):
                possible = inverse_gap_witnesses(prime, other)
                self.assertEqual({k for k in range(1, other) if hits[k*prime]},
                                 set(possible)-{0})

    def test_every_translated_window_on_a_balanced_product(self):
        p, q = 16411, 17093
        n = p*q
        self.assertEqual(n, 280513223)
        self.assertEqual(p.bit_length(), q.bit_length())
        W = 32*(isqrt(q)+1)
        self.assertEqual(W, 4192)
        witnesses = inverse_gap_witnesses(p, q)
        cumulative = [0, *accumulate(int(k in witnesses) for k in range(q))]
        counts = [cumulative[s+W]-cumulative[s] for s in range(1, q-W+1)]
        self.assertEqual((len(counts), min(counts), max(counts)), (12901, 2043, 2158))
        self.assertGreaterEqual(16*min(counts), W)
        self.assertEqual((counts.index(min(counts))+1, counts.index(max(counts))+1), (1042, 6283))
        k = min(set(witnesses)-{0})
        self.assertEqual(k, 6)
        a = 2+p*((witnesses[k]-2)*pow(p, -1, q) % q)
        b = (a+k*p) % n
        self.assertEqual((a, b), (226701556, 226800022))
        self.assertEqual((score_numerator(a, n) % n, score_numerator(b, n) % n),
                         (244761862, 244761862))
        self.assertNotEqual(a*b % n, 1)
        self.assertEqual(gcd(b-a, n), p)
        self.assertEqual(min(set(inverse_gap_witnesses(q, p))-{0})*q, 34186)


if __name__ == "__main__":
    unittest.main()
