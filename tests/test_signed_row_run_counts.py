"""Consecutive signed-square sites, using only direct residue enumeration."""

from math import isqrt
import unittest


class SignedRowRunCountsTests(unittest.TestCase):
    def test_runs_and_fourth_site(self):
        primes = [
            p for p in range(3, 1000, 4)
            if all(p % q for q in range(2, isqrt(p) + 1))
        ]
        quartic_controls = {}
        for p in primes:
            squares = {x * x % p for x in range(p)}
            other = {0} | (set(range(p)) - squares)

            def chi(x):
                residue = x % p
                return 0 if residue == 0 else (1 if residue in squares else -1)

            def centers(allowed, length):
                return {
                    x for x in range(p)
                    if all((x + offset) % p in allowed for offset in range(length))
                }

            for length in range(2, 6):
                plus = centers(squares, length)
                minus = centers(other, length)
                self.assertEqual({(-(j + length - 1)) % p for j in plus}, minus)
            for allowed in (squares, other):
                vertices = centers(allowed, 2)
                edges = centers(allowed, 3)
                self.assertEqual(4 * len(vertices), p + 1)
                self.assertEqual(8 * len(edges), p - 1 + 2 * chi(2))
                self.assertEqual(8 * len(vertices - edges), p + 3 - 2 * chi(2))
                if p > 3:
                    quartic = sum(chi(x * (x + 1) * (x + 2) * (x + 3)) for x in range(p))
                    self.assertEqual(
                        16 * len(centers(allowed, 4)),
                        p - 6 + quartic + 2 * (1 + chi(2)) * (1 + chi(3)),
                    )
                    if p in (7, 31):
                        quartic_controls[p] = chi(2), chi(3), quartic, len(centers(allowed, 4))
        self.assertEqual(len(primes), 87)
        self.assertEqual(quartic_controls, {7: (1, -1, -1, 0), 31: (1, -1, -9, 1)})
