"""Reproduce the fixed-width parity queries from exact binomial gcds."""
from math import gcd
import unittest


def decisions(n):
    word = []
    entry = 1
    for k in range(n):
        word.append(gcd(n, entry) > 1)
        entry = entry * (n-1-k) // (k+1)
    return word


def fixed_search(word, width):
    n = len(word)
    modulus, center = 1 << width, (n-1)//2
    lo, hi = 0, modulus//8
    queries = []
    while hi-lo > 1:
        mid = (lo+hi)//2
        residue = (center+4*mid) % modulus
        columns = range(residue, n, modulus)
        count = sum(word[k] for k in columns)
        queries.append((residue, count, len(columns)))
        if count % 2:
            lo = mid
        else:
            hi = mid
    candidates = [center+4*lo+j+1 for j in range(4)]
    edge, = [r for r in candidates if r % 8 in (1, (n-1) % 8)]
    square_residue = edge if edge % 2 else n-edge
    return square_residue % modulus, queries


def growing_search(word, width):
    ending, queries = 1, []
    for bits in range(4, width+1):
        modulus = 1 << bits
        parity = 0
        for r in (ending-1, ending):
            columns = range(r, len(word), modulus)
            parity ^= sum(word[k] for k in columns) % 2
            queries.append(columns)
        if parity == 0:
            ending += modulus//2
    return ending, queries


class PascalFixedLaneSearchTests(unittest.TestCase):
    def test_exact_parities_at_one_width(self):
        primes = (3, 5, 7, 11, 13, 17, 19, 23)
        for p in primes:
            for q in primes:
                if not p < q < 2*p:
                    continue
                n = p*q
                word = decisions(n)
                for width in range(3, 10):
                    m, c = 1 << width, (n-1)//2
                    bits = [sum(word[(c+i)%m::m]) % 2 for i in range(m//2+1)]
                    self.assertEqual((bits[0], bits[-1]), (1, 0))
                    self.assertEqual(bits, sorted(bits, reverse=True))
                    ending, queries = fixed_search(word, width)
                    self.assertEqual(ending, p*p % m)
                    self.assertEqual(len(queries), width-3)
                    self.assertEqual(len({r for r, _, _ in queries}), width-3)
                    self.assertLessEqual(sum(size for _, _, size in queries), (width-3)*(-(-n//m)))

    def test_five_fixed_lanes_vs_growing_widths(self):
        n = 4717
        word = decisions(n)
        ending, queries = fixed_search(word, 8)
        self.assertEqual(queries, [(118, 4, 18), (86, 3, 19), (102, 3, 19),
                                   (110, 3, 18), (114, 3, 18)])
        self.assertEqual(sum(size for _, _, size in queries), 92)
        self.assertEqual((ending, 53*89, 53**2 % 256), (249, n, 249))
        growing, scans = growing_search(word, 8)
        self.assertEqual((growing, len(scans), sum(map(len, scans))), (249, 10, 1144))
        self.assertEqual(len(set().union(*scans)), 1144)


if __name__ == "__main__":
    unittest.main()
