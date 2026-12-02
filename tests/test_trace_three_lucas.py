"""Replay the trace-three Lucas tests through independent Fibonacci doubling."""

from itertools import combinations
from math import gcd, isqrt
import unittest


def fibonacci_pair(n, modulus):
    if n == 0:
        return 0, 1
    a, b = fibonacci_pair(n//2, modulus)
    even = a * (2*b-a) % modulus
    odd = (a*a+b*b) % modulus
    return (odd, (even+odd) % modulus) if n % 2 else (even, odd)


def index(n):
    # All tested numbers are odd and coprime to five.
    return n-1 if n % 5 in (1, 4) else n+1


class TraceThreeLucasTest(unittest.TestCase):
    def test_selected_sum_and_gap(self):
        for n, r, residual in [(377, 7, 374), (1819, 3, 1675)]:
            e = index(n)
            self.assertEqual(fibonacci_pair(2*e, n)[0], 0)
            self.assertEqual(fibonacci_pair(2*(e//r), n)[0], residual)
            self.assertEqual(gcd(residual, n), 1)
        self.assertEqual((29-13) % 49, (-(377-1)) % 49)
        self.assertEqual((17+107) % 81, (-(1819+1)) % 81)
        self.assertEqual(fibonacci_pair(2*index(329), 329), (0, 281))
        self.assertEqual(fibonacci_pair(2*index(11663), 11663), (0, 1))

    def test_every_eligible_twenty_bit_product(self):
        primes = [p for p in range(512, 1024) if all(p%d for d in range(2, isqrt(p)+1))]
        total = scalar = identity = 0
        for p, q in combinations(primes, 2):
            n = p*q
            if n.bit_length() != 20:
                continue
            total += 1
            u, next_value = fibonacci_pair(2*index(n), n)
            g = gcd(index(p), index(q))
            self.assertEqual(u == 0, fibonacci_pair(2*g, n)[0] == 0)
            scalar += u == 0
            identity += (u, next_value) == (0, 1)
        self.assertEqual((total, scalar, identity), (1718, 5, 4))
