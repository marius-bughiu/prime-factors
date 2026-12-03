import unittest
from itertools import product

from experiments.projective_word_moments import jacobi


class CompressedFirstThirdTests(unittest.TestCase):
    def test_exact_round_budgets(self):
        for keep, den, draws in [(41, 52, 3), (369, 400, 9), (981, 1000, 37)]:
            self.assertLessEqual(2 * keep**draws, den**draws)
            self.assertGreater(2 * keep**(draws-1), den**(draws-1))
        self.assertLess(177148**4 // 4 + 2, 2**68)
        self.assertLess(26**4 // 4 + 2, 2**17)
        self.assertEqual(14**4 // 4 + 2 - 1, 9605)

    def test_toy_conditional_schedules_and_actual_readings(self):
        width, number = 211, 437
        sites = range(1, (width+2)//3 + 1)
        first = (1, 2)
        # Bounded verifier. Each continuation is fixed before replaying the measured bits.
        followup = {
            (0, 0): (6, 7, 63, 8, 10),
            (0, 1): (14, 16, 25, 51),
            (1, 0): (3, 5, 23, 7),
            (1, 1): (3, 24, 14, 56),
        }
        predictions = set()
        for a in range(1, width):
            b = number * pow(a, -1, width) % width
            predictions.add(tuple((j*a % width + j*b % width) % 2 for j in sites))
        self.assertEqual(len(predictions), 53)

        def at(word, selected):
            return tuple(word[j-1] for j in selected)

        for key in product((0, 1), repeat=2):
            compatible = [word for word in predictions if at(word, first) == key]
            self.assertEqual(len({at(word, followup[key]) for word in compatible}), len(compatible))

        # Direct inclusive Jacobi sums use only the product. Compute the full observation
        # independently so the seven-site prediction can be checked at every unqueried site.
        prefix = [0]
        for x in range(1, max(sites)*number//width + 1):
            prefix.append(prefix[-1] + jacobi(x, number))
        measured = tuple((prefix[j*number//width] - j*(number % (2*width))//width - j//width) % 2
                         for j in sites)
        key = at(measured, first)
        selected = first + followup[key]
        self.assertEqual(selected, (1, 2, 6, 7, 63, 8, 10))
        self.assertEqual(at(measured, selected), (0, 0, 0, 0, 1, 0, 1))
        surviving = {w for w in predictions if at(w, selected) == at(measured, selected)}
        self.assertEqual(surviving, {measured})
        self.assertEqual(sum(measured), 44)
        self.assertEqual((max(selected)*number//width, max(sites)*number//width), (130, 147))
