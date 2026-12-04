"""Finite controls for the rigidity of bounded, integer Pascal weights."""
from itertools import accumulate, product
from math import comb, gcd, lcm
import unittest


def minimum_multiplier(weights):
    denominators = (k // gcd(k, mass) for k, mass in enumerate(accumulate(weights), 1))
    return lcm(*denominators)


class PascalBoundedWeightsTests(unittest.TestCase):
    def test_three_value_windows_freeze_by_the_proved_cutoff(self):
        counts = [0] * 4
        for weights in product((-1, 0, 1), repeat=9):
            divisor = minimum_multiplier(weights)
            for t in range(1, 5):
                if t % divisor:
                    continue
                counts[t - 1] += 1
                cutoff = 2 * t
                terminal = weights[cutoff]
                self.assertEqual(sum(weights[:cutoff]), cutoff * terminal)
                self.assertTrue(all(w == terminal for w in weights[cutoff:]))
        self.assertEqual(counts, [5, 9, 13, 23])

    def test_two_values_leave_no_early_excursions(self):
        for t in range(1, 5):
            admitted = [weights for weights in product((0, 1), repeat=10)
                        if t % minimum_multiplier(weights) == 0]
            self.assertEqual(admitted, [(0,) * 10, (1,) * 10])

    def test_eventually_constant_with_and_without_compensation(self):
        # A surplus at index 42 is paid back one index later.
        balanced = [1] * 120
        balanced[42:44] = [2, 0]
        self.assertEqual(minimum_multiplier(balanced), 43)
        self.assertEqual(sum(balanced[:44]), 44)
        # Dropping the repayment leaves a surplus of one at every later length.
        unbalanced = balanced.copy()
        unbalanced[43] = 1
        for k in range(43, len(unbalanced) + 1):
            mass = sum(unbalanced[:k])
            self.assertEqual(mass, k + 1)
            self.assertEqual(k // gcd(k, mass), k)

    def test_exact_row_for_a_three_value_weight(self):
        n = 3139
        self.assertEqual(n, 43 * 73)
        weights = [1] * 90
        weights[42:44] = [2, 0]
        values = [(-1)**k * comb(n - 1, k) for k in range(len(weights) + 1)]
        for transformed in (values, [3*x**2 - x + 5 for x in values]):
            mass = weighted = 0
            for k, w in enumerate(weights):
                mass += w
                weighted += w * transformed[k]
                delta = weighted - mass * transformed[k + 1]
                self.assertEqual(43 * delta % n, 0)
                if transformed is values and k + 1 in (42, 43, 44):
                    self.assertEqual(delta % n, {42: 0, 43: 73, 44: 73}[k + 1])


if __name__ == "__main__":
    unittest.main()
