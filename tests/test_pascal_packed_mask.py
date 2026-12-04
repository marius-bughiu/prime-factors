"""Build each Pascal word from binomial coefficients and verify its integer gcd."""
from math import comb, gcd
import unittest


def unit_word(n):
    return [int(gcd(comb(n-1, i), n) == 1) for i in range(n)]


def pack(bits, base):
    value = 0
    for digit in reversed(bits):
        value = base*value + digit
    return value


class PascalPackedMaskTests(unittest.TestCase):
    def test_exact_packed_gcd_and_projection(self):
        primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
        for i, p in enumerate(primes):
            for q in primes[i+1:]:
                n = p*q
                if n > 550:
                    continue
                word = unit_word(n)
                self.assertEqual(len(word), pack(word, 2).bit_length())
                live = sum(word[::p])
                for b in (2, 3, 4, 5, 7, p+1):
                    observed = gcd(pack(word, b), b**n - 1)
                    repeat = (b**p - 1) // (b-1)
                    self.assertEqual(observed, repeat*gcd(b-1, live))
                binary = gcd(pack(word, 2), 2**n - 1)
                self.assertEqual(binary, 2**p - 1)
                self.assertEqual(((2**n - 1)//binary).bit_length(), n-p+1)
                if p % 2:
                    self.assertTrue(all(gcd(m, binary) == 1 for m in range(1, 2*p+1)))

        # A nonbalanced example distinguishing the count factor and unrelated moduli.
        n = 517
        word = unit_word(n)
        self.assertEqual((sum(word), sum(word[::11])), (165, 15))
        numerator = pack(word, 2)
        period = 2**n - 1
        self.assertEqual(gcd(numerator, period), 23*89)
        self.assertEqual((gcd(numerator, 7), gcd(period, 7)), (7, 1))
        for modulus in (23, 89):
            self.assertEqual(gcd(numerator % modulus, period % modulus, modulus), modulus)
            self.assertEqual(next(k for k in range(1, modulus) if pow(2, k, modulus) == 1), 11)
        self.assertEqual(gcd(pack(word, 4), 4**n-1), 4194303)
        self.assertEqual(gcd(pack(word, 5), 5**n-1), 12207031)

        # Just outside q <= 2p, the product projection can retain q.
        n = 11*23
        self.assertEqual(gcd(pack(unit_word(n), 2), 2**n-1, n), 23)


if __name__ == "__main__":
    unittest.main()
