"""Compare a powered unit seed and an unconditioned trace seed on the same product."""

import json
import unittest
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path

from experiments.line_powers import search, trace_power
from scripts.factor import certificate_witness
from scripts.render_site import case_row


FIXTURES = Path(__file__).resolve().parents[1] / "benchmarks" / "line-powers.json"
CASE_ID = "public-seed-triple-minus-2048"
R, S, T = (k * 2**128 + 1 for k in (21, 111, 123))


def seeded_trace_gcd(u, n):
    """Apply the quadratic step to the trace of the powered unit."""
    y = pow(u, n - 1, n)
    x = (y + pow(y, -1, n)) % n
    return gcd(x * x - 2 - x, n)


class ChebyshevPublicSeedFamilyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.case = next(case for case in json.loads(FIXTURES.read_text()) if case["id"] == CASE_ID)
        cls.n = int(cls.case["n"])
        cls.p, cls.q = map(int, cls.case["factors"])

    def test_exact_unit_probability(self):
        for g in (2, 6, 12, 14):
            p, q = 3*g + 1, 5*g + 1
            n = p*q
            with self.subTest(g=g):
                counts = Counter()
                for u in range(n):
                    if gcd(u, n) == 1:
                        trace_gcd = seeded_trace_gcd(u, n)
                        self.assertEqual(trace_gcd, gcd(pow(u, 3*(n - 1), n) - 1, n))
                        counts[trace_gcd] += 1
                self.assertEqual(counts, {p: 12*g*g, n: 3*g*g})
                self.assertEqual(Fraction(counts[p], sum(counts.values())), Fraction(4, 5))

    def test_constructed_primes_and_partial_order_certificates(self):
        a = 2**520 * R
        # First solve 3G+2 = 0 mod S with G already a multiple of a.
        first = a * ((-2 * pow(3*a, -1, S)) % S)
        stride = a*S
        # The second adjustment preserves both earlier congruences.
        origin = first + stride * (((-2 - 5*first) * pow(5*stride, -1, T)) % T)
        period = stride*T
        lower = 3*2**1020
        start = origin + ((lower - origin + period - 1) // period)*period
        self.assertLessEqual(lower, start)
        self.assertLess(start, lower + period)
        g = start + 273141*period
        self.assertEqual((3*g + 1, 5*g + 1), (self.p, self.q))
        self.assertEqual((self.p*self.q, self.n.bit_length()), (self.n, 2048))
        self.assertEqual(gcd(self.p - 1, self.q - 1), g)
        for prime, base in ((self.p, 11), (self.q, 3)):
            with self.subTest(base=base):
                self.assertEqual(prime.bit_length(), 1024)
                self.assertEqual((prime - 1) % (2**520), 0)
                self.assertLessEqual(prime, (2**520)**2)
                self.assertEqual(pow(base, (prime - 1)//2, prime), prime - 1)
                witness = certificate_witness(prime)
                self.assertIsNotNone(witness)
                self.assertTrue(witness.partial_order)
                order = prod(ell**e for ell, e in witness.powers)
                self.assertGreaterEqual(order*order, prime)
                self.assertEqual(pow(witness.root, order, prime), 1)
                for ell, _ in witness.powers:
                    self.assertEqual(gcd(pow(witness.root, order//ell, prime) - 1, prime), 1)

    def test_promised_ratio_square_recovery(self):
        # This comparator takes only the product and the promised ratio 3:5.
        root = isqrt(15*self.n + 1)
        self.assertEqual(root*root, 15*self.n + 1)
        g, remainder = divmod(root - 4, 15)
        self.assertEqual(remainder, 0)
        self.assertEqual((3*g + 1, 5*g + 1), (self.p, self.q))
        self.assertNotEqual(isqrt(15*143 + 1)**2, 15*143 + 1)

    def test_unconditioned_quadratic_repeat_bound(self):
        # For a uniform x modulo N, any proper split requires a repeat
        # in at least one local field. The torus root counts bound that union.
        for modulus, k in ((R, 21), (S, 111), (T, 123)):
            self.assertEqual(pow(2, k*2**126, modulus), modulus - 1)
        self.assertLess(10**12, 2**126)
        caps = []
        for prime, minus, plus in ((self.p, R, S), (self.q, R, T)):
            self.assertEqual((prime - 1) % minus, 0)
            self.assertEqual((prime + 1) % plus, 0)
            twice = (prime - 1)//minus + (prime + 1)//plus
            self.assertEqual(twice % 2, 0)
            caps.append(twice//2)
        p_cap, q_cap = caps
        union_cap = self.n - (self.p - p_cap)*(self.q - q_cap)
        upper = Fraction(union_cap, self.n)
        self.assertLess(upper, Fraction(1, 2**132))
        self.assertGreater(upper, Fraction(1, 2**133))

    def test_pages_renders_the_full_size_exponent(self):
        case = self.case
        row = dict(case, method="line-powers", bits=self.n.bit_length(), verified=True,
                   discovery_seconds=0.0, verification_seconds=0.0, wall_seconds=0.0,
                   certificate="proofs/example.lean",
                   line_powers={"exponent": case["exponent"], "max_seeds": case["max_seeds"],
                                "work": case["work"]})
        self.assertIn("Ordinary power at 3(N − 1)", case_row(row))

    def test_base_two_trace_and_one_power_search(self):
        n = self.n
        self.assertEqual(seeded_trace_gcd(2, n), self.p)
        initial_trace = (2 + pow(2, -1, n)) % n
        powered_trace = trace_power(initial_trace, n - 1, n)
        self.assertEqual(gcd(powered_trace**2 - 2 - powered_trace, n), self.p)
        self.assertEqual(gcd(pow(2, 3*(n - 1), n) - 1, n), self.p)
        case = self.case
        receipt = search(n, case["exponent"], case["start"], case["max_seeds"])
        self.assertEqual(receipt, {
            "outcome": "factor", "factor": self.p, "seed": 2,
            "work": {"labels": 1, "gcds": 1, "ladder_steps": 0, "modular_powers": 1},
        })
        for key in ("outcome", "seed", "work"):
            self.assertEqual(receipt[key], case[key])
        self.assertEqual(search(n, case["exponent"], 1, 1)["outcome"], "budget")


if __name__ == "__main__":
    unittest.main()
