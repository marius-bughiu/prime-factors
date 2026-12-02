"""Small fixed census on public products of two 8-bit primes."""

from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import unittest


@lru_cache(maxsize=None)
def small_orders(prime):
    """Orders of the six ratios of the fixed four bases, by direct iteration."""
    orders = []
    for a, b in combinations((1, 2, 3, 4), 2):
        residue = a * pow(b, -1, prime) % prime
        term = residue
        order = 1
        while term != 1:
            term = term * residue % prime
            order += 1
        orders.append(order)
    return orders


class SignedMonicPowerPopulationTests(unittest.TestCase):
    def test_exact_width_products(self):
        primes = [
            p for p in range(128, 256)
            if all(p % d for d in range(2, isqrt(p) + 1))
        ]
        products = admitted = incidences = 0
        for p, q in combinations(primes, 2):
            n = p * q
            if n < 32768:
                continue
            products += 1
            hits = []
            for b, c in product(range(-2, 3), repeat=2):
                e = n * n + b * n + c
                self.assertGreater(e, 0)
                outcomes = []
                for prime in (p, q):
                    values = {pow(a, e, prime) for a in (1, 2, 3, 4)}
                    match = len(values) < 4
                    self.assertEqual(match, any(e % order == 0 for order in small_orders(prime)))
                    outcomes.append(match)
                if any(outcomes):
                    hits.append((b, c, *outcomes))
            if n == 47083:
                self.assertEqual(hits, [(-2, 1, True, False)])
            if n == 33823:
                self.assertFalse(hits)
            admitted += bool(hits)
            incidences += len(hits)
        self.assertEqual((products, admitted, incidences), (148, 125, 404))
