"""Finite-field controls using direct iteration through the first repeated value."""
from math import isqrt
import unittest


def orbit(seed, prime):
    path = []
    position = {}
    x = seed % prime
    while x not in position:
        position[x] = len(path)
        path.append(x)
        x = (x*x - 2) % prime
    return path, position[x], len(path)-position[x]


def split_shape(z, p):
    order = 1
    v = z
    while v != 1:
        order += 1
        v = (v*z) % p
    tail = 0
    while order % 2 == 0:
        order //= 2
        tail += 1
    period = 1
    while pow(2, period, order) not in {1 % order, -1 % order}:
        period += 1
    return tail, period


class ChebyshevOrbitShapeRealization(unittest.TestCase):
    def test_all_split_units_at_small_primes(self):
        for p in range(3, 80, 2):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            for z in range(1, p):
                seed = z + pow(z, -1, p)
                path, mu, length = orbit(seed, p)
                self.assertEqual((mu, length), split_shape(z, p), (p,z))
                states = path + path[mu:]*2
                for j, later in enumerate(states):
                    for i, earlier in enumerate(states[:j]):
                        self.assertEqual(earlier == later,
                                         mu <= i and (j-i) % length == 0)

    def test_one_seed_at_two_primes(self):
        seed = 27888
        self.assertEqual(241*311, 74951)
        self.assertEqual(orbit(seed,241), ([173,43,160,52,51,189],4,2))
        self.assertEqual(orbit(seed,311), ([209,139,37,123,199,102],1,5))
        self.assertEqual((17+pow(17,-1,241))%241, seed%241)
        self.assertEqual((11+pow(11,-1,311))%311, seed%311)
