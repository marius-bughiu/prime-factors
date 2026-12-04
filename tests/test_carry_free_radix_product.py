"""Arithmetic controls for the radix readout on small and synthetic inputs."""

from itertools import product
from math import gcd, isqrt
import json
from pathlib import Path
import unittest


def readout(radix, n):
    high, remainder = divmod(n, radix*radix)
    middle, low = divmod(remainder, radix)
    discriminant = middle*middle - 4*high*low
    if not high or discriminant < 0:
        return None
    root = isqrt(discriminant)
    if root*root != discriminant or (middle+root) % 2:
        return None
    divisor = gcd(n, high*radix + (middle+root)//2)
    return divisor if 1 < divisor < n else None


class CarryFreeRadixProductTests(unittest.TestCase):
    def test_two_orientations_and_a_carry(self):
        # The same public calculation can recover either prime.
        self.assertEqual(readout(128, 257*389), 389)
        self.assertEqual(readout(128, 641*389), 389)
        self.assertIsNone(readout(4, 13*19))

    def test_carry_free_primitive_linear_factors(self):
        orientations = set()
        for radix in range(2, 17):
            for a, b, c, d in product(range(1, 5), repeat=4):
                if b*d >= radix or a*d+b*c >= radix:
                    continue
                p, q = a*radix+b, c*radix+d
                if gcd(p, a) != 1 or gcd(q, c) != 1:
                    continue
                expected = q if a*d >= b*c else p
                self.assertEqual(readout(radix, p*q), expected)
                orientations.add(a*d >= b*c)
        self.assertEqual(orientations, {False, True})

    def test_radices_on_the_constructed_full_width_product(self):
        fixture_file = Path(__file__).resolve().parents[1] / "benchmarks" / "cases.json"
        case = next(row for row in json.loads(fixture_file.read_text())
                    if row["id"] == "bounded-power-menu-obstruction-2048")
        n = int(case["n"])
        factor = readout(1 << ((n.bit_length()+2)//3), n)
        self.assertEqual(factor, 12518*(32837*2**995+1)+1)
        self.assertEqual(n//factor, 11286*(42447*2**995+1)+1)
        successes = []
        for width in range(1, n.bit_length()+1):
            candidate = readout(1 << width, n)
            if candidate is not None:
                self.assertEqual(candidate, factor)
                successes.append(width)
        self.assertEqual(successes, list(range(520, 997)))
