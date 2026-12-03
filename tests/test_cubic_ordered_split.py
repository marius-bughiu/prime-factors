"""Count individual permutation labels on supplied ordered unit triples."""

from collections import Counter
from itertools import permutations, product
from math import gcd
import unittest

LABELS = tuple(permutations(range(3)))


def weight(p, k, label):
    m = p - 1
    g = gcd(k - 1, m)
    c = gcd(g, 3)
    moved = sum(i != j for i, j in enumerate(label))
    if moved == 0:
        return g*g - 3*g + 2*c
    if moved == 2:
        return gcd(k*k - 1, m) - g
    return gcd(k*k + k + 1, m) - c


def label_of(row, image):
    if set(row) != set(image):
        return None
    return tuple(row.index(t) for t in image)


def odd(label):
    return sum(i != j for i, j in enumerate(label)) == 2


def coefficients(triple, modulus):
    x, y, z = triple
    return (x + y + z) % modulus, (x*y + x*z + y*z) % modulus


def raw_product(p, q):
    n = p*q
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    good = 0
    cells = Counter()
    agree = even_agree = 0
    for a, b in product(units, repeat=2):
        row = (a, b, pow(a*b, -1, n))
        if any(gcd(row[i] - row[j], n) != 1 for i, j in ((0, 1), (0, 2), (1, 2))):
            continue
        good += 1
        image = tuple(pow(x, n, n) for x in row)
        # Equality of both symmetric sums is the supplied coefficient reading.
        stationary = coefficients(image, n) == coefficients(row, n)
        left = label_of(tuple(x % p for x in row), tuple(x % p for x in image))
        right = label_of(tuple(x % q for x in row), tuple(x % q for x in image))
        assert stationary == (left is not None and right is not None)
        if stationary:
            cells[left, right] += 1
            global_label = label_of(row, image)
            assert (global_label is not None) == (left == right)
            agree += left == right
            even_agree += odd(left) == odd(right)
    all_stationary = sum(cells.values())
    return good, all_stationary, all_stationary - agree, all_stationary - even_agree, cells


class CubicOrderedSplitTests(unittest.TestCase):
    def test_six_individual_labels(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 31):
            rows = [(x, y, pow(x*y, -1, p)) for x, y in product(range(1, p), repeat=2)]
            for k in range(1, 30):
                counts = Counter(label_of(row, tuple(pow(x, k, p) for x in row))
                                 for row in rows if len(set(row)) == 3)
                for label in LABELS:
                    self.assertEqual(counts[label], weight(p, k, label))

    def test_actual_global_readings(self):
        for p, q, stats in ((5, 7, (144, 72, 48, 0)), (11, 13, (8208, 0, 0, 0)),
                            (13, 17, (23940, 540, 408, 216)), (17, 19, (57960, 864, 576, 0)),
                            (11, 19, (19872, 288, 192, 0)),
                            (23, 43, (690480, 1440, 1200, 720))):
            good, preserved, different, parity, cells = raw_product(p, q)
            self.assertEqual((good, preserved, different, parity), stats)
            for s, t in product(LABELS, repeat=2):
                self.assertEqual(cells[s, t], weight(p, q, s)*weight(q, p, t))

    def test_twin_larger_prime_and_rare_smaller_prime_cycles(self):
        for p in (5, 11, 17, 29, 41, 521):
            q = p+2
            for label in LABELS:
                moved = sum(i != j for i, j in enumerate(label))
                self.assertEqual(weight(q, p, label), q-3 if moved == 2 else 0)
                term = {0: 0, 2: gcd(p-1, 8)-2, 3: gcd(p-1, 13)-1}[moved]
                self.assertEqual(weight(p, q, label), term)
