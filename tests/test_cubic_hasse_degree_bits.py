"""Public bit-lifting model and the singular binary gap example."""

from math import isqrt
import unittest


def lift(n, d, width):
    x = 1
    for i in range(1, width):
        if (x*(x+d+1)-2*n) % (1 << (i+1)):
            x += 1 << i
    return x


def primes(bound):
    return [p for p in range(5, bound) if all(p % t for t in range(2, isqrt(p)+1))]


class CubicHasseDegreeBitsTests(unittest.TestCase):
    def test_partial_words_on_bounded_prime_pairs(self):
        for p in (p for p in primes(150) if p % 6 == 5):
            for q in (q for q in primes(150) if q % 6 == 1 and p < 2*q):
                n = p*q
                d = min((p-1)//2, q-p if p < q else 2*q-p-1)
                for width in range(2, 11):
                    m = 1 << width
                    bits = d % m
                    if bits % 2:
                        self.assertEqual(p % (2*m), (2*bits+1) % (2*m))
                    else:
                        x = lift(n % m, bits, width)
                        self.assertEqual((x*(x+bits+1)-2*n) % m, 0)
                        if bits % 4 != (n-1) % 4:
                            self.assertIn(p % m, ((2*bits+1) % m, x))
        self.assertEqual(lift(1643, 8, 8), 53)

    def test_all_64_gap_words_are_compatible(self):
        p, q, d = 191, 193, 2
        n = p*q
        self.assertEqual(n, 36863)
        self.assertEqual((n+1) % 4096, 0)
        actual = [x for x in range(4096) if (x*(x+d)-n) % 4096 == 0]
        self.assertEqual(actual, list(range(63, 4096, 64)))
        self.assertIn(p, actual)
