"""Low-ordinate ranks from independently sorted logarithmic periods."""
from decimal import Decimal, localcontext
from math import isqrt
import unittest


class MissingEulerLowZerosTests(unittest.TestCase):
    def test_equal_width_prime_pairs_and_exact_first_reversals(self):
        primes = [n for n in range(2, 128) if all(n % d for d in range(2, isqrt(n)+1))]
        for i, p in enumerate(primes):
            for q in primes[i+1:]:
                bits = p.bit_length()
                if q.bit_length() != bits:
                    continue
                first = 2*bits - 1
                # Normalize all heights by 2*pi. The labels come from sorting
                # the measured periods, independently of the integer criterion.
                arrivals = sorted((k/Decimal(r).ln(), r) for r in (p, q)
                                  for k in range(1, bits+2))
                self.assertEqual([r for _, r in arrivals[:first]], [q, p]*(bits-1)+[q])
                for k in range(1, bits+2):
                    self.assertEqual(k/Decimal(p).ln() < (k+1)/Decimal(q).ln(),
                                     q**(2*k+1) < (p*q)**(k+1))

        for p, q, first in ((17, 31, 5), (17, 19, 26), (257, 509, 9)):
            self.assertTrue(all(q**k < p**(k+1) for k in range(1, first)))
            self.assertGreater(q**first, p**(first+1))
            arrivals = sorted((k/Decimal(r).ln(), r) for r in (p, q)
                              for k in range(1, first+2))
            self.assertEqual([r for _, r in arrivals[:2*first]], [q, p]*(first-1)+[q, q])
        self.assertEqual(257*509, 130813)

    def test_arbitrary_time_count_and_one_zero_threshold(self):
        p, q = 17, 31
        logp, logq, logn = (Decimal(x).ln() for x in (p, q, p*q))
        observed = set()
        for i in range(1, 150):
            t = Decimal(i)/40  # t is the height divided by 2*pi.
            count = int(t*logp) + int(t*logq)
            observed.add(int(t*logn) - count)
        self.assertEqual(observed, {0, 1})
        for x in range(isqrt(p*q)+1, q+5):
            logx = Decimal(x).ln()
            self.assertEqual(int(logp/logx) + int(logq/logx), int(q >= x))

    def test_precision_at_the_top_of_the_1024_bit_candidate_band(self):
        with localcontext() as ctx:
            ctx.prec = 380
            x = Decimal(2**1024 - 3)
            y = x + 2
            pi = Decimal("3.14159265358979323846264338327950288419716939937510")
            radius = pi * (y/x).ln() / (x.ln()*y.ln())
            for harmonic, bits in ((1, 1040), (1024, 1030)):
                error = harmonic * radius
                self.assertLess(Decimal(2)**(-bits-1), error)
                self.assertLess(error, Decimal(2)**(-bits))


if __name__ == "__main__":
    unittest.main()
