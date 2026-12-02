"""Enumerate the two-power witness counts on bounded prime pairs."""
import unittest
from itertools import combinations
from math import gcd, isqrt


class FermatPassTest(unittest.TestCase):
    def test_exact_unit_kernels(self):
        for p, q in [(5, 7), (7, 13), (11, 19), (17, 29), (19, 31)]:
            n, g = p*q, gcd(p-1, q-1)
            passing = [a for a in range(1, n) if pow(a, n-1, n) == 1]
            self.assertEqual(len(passing), g*g)
            for e in range(1, n):
                if (n-1) % e == 0:
                    hits = sum(pow(a, e, n) != 1 for a in passing)
                    self.assertEqual(hits, g*g-gcd(e, g)**2)

    def test_selected_sum_lane(self):
        n = 35_851_037
        exponent = n-1
        self.assertEqual(pow(2, exponent, n), 1)
        self.assertEqual(pow(2, exponent//2, n), n-1)
        residues = [pow(2, exponent//r, n) for r in (13, 47)]
        self.assertEqual(residues, [10_577_767, 29_133_459])
        self.assertEqual([gcd(v-1, n) for v in residues], [1, 1])
        self.assertEqual([s for s in range(8192, 16384) if (s-n-1) % (13*47)**2 == 0],
                         [12_222])

    def test_equal_nonidentity_outputs(self):
        n = 636679
        exponent = n-1
        values = [pow(a, exponent, n) for a in range(2, 9)]
        self.assertNotIn(1, values)
        self.assertEqual((values[1], values[3]), (525220, 525220))
        u = 5 * pow(3, -1, n) % n
        self.assertEqual(u, 212228)
        self.assertEqual(pow(u, exponent, n), 1)
        residues = [pow(u, exponent//r, n) for r in (3, 7)]
        self.assertEqual(residues, [504125, 288968])
        self.assertEqual([gcd(v-1, n) for v in residues], [1, 1])
        self.assertEqual(n % 5, 4)
        self.assertEqual(pow(2*n//5, exponent, n), 1)
        sums = [s for s in range(1024, 2048) if (s-n-1) % (9*7)**2 == 0]
        self.assertEqual(sums, [1640])

    def test_all_ten_bit_prime_pairs(self):
        primes = [p for p in range(512, 1024) if all(p%d for d in range(2, isqrt(p)+1))]
        counts = {h: [0, 0, 0] for h in (5, 8, 16, 32)}
        total = 0
        for p, q in combinations(primes, 2):
            n = p*q
            if n.bit_length() != 20:
                continue
            total += 1
            values = [pow(a, n-1, n) for a in range(1, 33)]
            for h, row in counts.items():
                row[0] += 1 in values[1:h]
                row[1] += len(set(values[:h])) < h
                row[2] += min(len({v%p for v in values[:h]}), len({v%q for v in values[:h]})) < h
            self.assertEqual(
                len(set(values[:5])) < 5,
                any(pow(k*n//d, n-1, n) == 1 for d in range(2, 6) for k in range(1, d)),
            )
        self.assertEqual(total, 1718)
        self.assertEqual(counts, {5: [7, 14, 125], 8: [8, 15, 210],
                                  16: [16, 38, 360], 32: [28, 91, 865]})

    def test_partial_equality_at_one_prime(self):
        n = 536131
        x, y = (pow(a, n-1, n) for a in (3, 4))
        self.assertEqual((x, y, gcd(y-x, n)), (97791, 214106, 541))
        self.assertEqual(n//541, 991)
