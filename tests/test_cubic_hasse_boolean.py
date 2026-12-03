"""Literal translated coefficient checks for the binary observation model."""

from collections import Counter
from math import comb, gcd
import unittest


def readings(n, b):
    h = (n-1)//2
    terms = [(3*j-2*h, comb(h, j)*pow(b, h-j, n)*comb(3*j, 2*h) % n)
             for j in range((2*h+2)//3, h+1)]
    return [sum(c*pow(t, i, n) for i, c in terms) % n for t in range(n)]


def difference(row, step, modulus):
    return [(row[(i+step) % len(row)]-x) % modulus for i, x in enumerate(row)]


class HasseBooleanTests(unittest.TestCase):
    def test_ten_cube_orbits_at_341(self):
        n, q = 341, 31
        by_size = Counter()
        masks = set()
        for b in range(1, q):
            mask = tuple(i for i, v in enumerate(readings(n, b)[:q]) if not v)
            masks.add(mask)
            by_size[len(mask)] += 1
        self.assertEqual(by_size, {1: 20, 4: 10})
        self.assertEqual(len(masks), 11)
        blocks = [set(mask)-{0} for mask in masks if len(mask) > 1]
        self.assertEqual(set.union(*blocks), set(range(1, q)))
        self.assertEqual(sum(map(len, blocks)), q-1)

    def test_numeric_and_boolean_at_35(self):
        n, q = 35, 7
        raw = readings(n, 1)
        self.assertEqual(raw[:q], [0, 10, 5, 20, 20, 5, 10])
        mask = [int(x == 0) for x in raw]
        second = difference(difference(raw, 1, n), 1, n)
        self.assertEqual(set(second), {20})
        self.assertEqual(set(difference(second, 1, n)), {0})
        self.assertEqual({t for t in range(n) if mask[t:] + mask[:t] == mask}, set(range(0, n, q)))
        self.assertFalse(any((x+1) % n == 0 for x in raw))
        for step in range(1, q):
            at_q = mask[:q]
            for k in range(q):
                self.assertEqual(sum(x != 0 for x in at_q), k+1)
                if k == q-1:
                    self.assertEqual(set(at_q), {1})
                at_q = difference(at_q, step, q)
            self.assertEqual(set(at_q), {0})
        at_p = mask[:q]
        for _ in range(3*q):
            self.assertGreater(sum(x != 0 for x in at_p), 0)
            at_p = difference(at_p, 1, 5)

    def test_hidden_units_at_209(self):
        p, q = 11, 19
        by_mask = Counter()
        masks = []
        for b in range(1, q):
            row = readings(p*q, b)
            mask = tuple(t for t in range(q) if row[t] == 0)
            self.assertEqual(mask, tuple(t for t in range(q) if t*t*(330*b+3003*t**3) % q == 0))
            self.assertTrue(all((row[t] == 0) == (t % q in mask) for t in range(p*q)))
            count = Counter(gcd(t, p*q) for t, value in enumerate(row) if value == 0)
            z = len(mask)
            self.assertEqual(count, +Counter({1: (p-1)*(z-1), p: z-1, q: p-1, p*q: 1}))
            disagreements = sum(((x in mask) != (y in mask)) for x in range(q) for y in range(q) if x != y)
            self.assertEqual(disagreements, 2*z*(q-z))
            by_mask[mask] += 1
            masks.append(mask)
        self.assertEqual(by_mask[(0,)], 12)
        orbits = [m for m in by_mask if len(m) == 4]
        self.assertEqual(len(orbits), 6)
        self.assertTrue(all(by_mask[orbit] == 1 for orbit in orbits))
        self.assertIn((0, 4, 6, 9), orbits)
        reps = [m[1] for m in orbits]
        for used in range(7):
            cells = {}
            for m in masks:
                transcript = tuple(t in m for t in reps[:used])
                cells.setdefault(transcript, Counter())[len(m)] += 1
            self.assertEqual(sum(max(counts.values()) for counts in cells.values()), 12+used)
        work = sum(next((i for i, t in enumerate(reps, 1) if t in m), len(reps)) for m in masks)
        self.assertEqual(work, 93)
