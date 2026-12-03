"""Check the two mixed-prime anchors on bounded, explicitly supplied prime pairs."""

from collections import Counter, deque
from math import comb, isqrt
import unittest


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def coefficients(stop):
    a, b = 1, 3
    yield a
    for k in range(stop):
        yield b
        a, b = b, 3*((2*k+3)*b + (k+1)*a) // (k+2)


def multinomial(n):
    return sum(comb(n, 2*j)*comb(2*j, j)*3**(n-j) for j in range(n//2+1))


def census(limit):
    """Count four cross-zero patterns in the exact integers for primes strictly below limit."""
    primes = [p for p in range(5, limit, 2) if prime(p)]
    table = list(coefficients(limit//2))
    counts = Counter()
    for i, p in enumerate(primes):
        for q in primes[i+1:]:
            if q >= 2*p:
                break
            if p % 3 == q % 3:
                continue
            inert, split = (p, q) if p % 3 == 2 else (q, p)
            counts[table[split//2] % inert == 0, table[inert//2] % split == 0] += 1
    return counts


class TwoAnchorsTests(unittest.TestCase):
    def test_control_rescued(self):
        p, q = 191, 337
        values = deque(coefficients((p*q+1)//2), maxlen=2)
        self.assertEqual([x % (p*q) for x in values], [0, 4718])
        self.assertEqual(multinomial(q//2) % p, 183)
        self.assertEqual(multinomial(p//2) % q, 0)
        self.assertEqual(multinomial(p//2+1) % p, 31)

    def test_unbalanced_counterexample(self):
        p, q = 59, 52369
        self.assertTrue(prime(p) and prime(q))
        last = deque(coefficients(q//2), maxlen=1)[0]
        self.assertEqual(last % p, 0)
        self.assertEqual(multinomial(p//2) % q, 0)
        self.assertEqual(multinomial(47) % p, 0)
        self.assertEqual((q//2) % p, 47)

    def test_small_census(self):
        self.assertEqual(census(500), {(False, False): 956, (True, False): 6, (False, True): 4})

    def test_prime_zero_blocks(self):
        for p in (5, 7, 11, 13, 17, 47, 59):
            table = list(coefficients(p*p))
            for m in range(1, p):
                if table[m] % p == 0:
                    self.assertTrue(all(x % p == 0 for x in table[p*m:p*(m+1)]))
                    self.assertNotEqual(table[p*m-1] % p, 0)
                    self.assertNotEqual(table[p*(m+1)] % p, 0)
