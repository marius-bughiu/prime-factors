import unittest
from collections import defaultdict

from experiments.joint_dyadic_sum_menus import PANELS, direct, panel_states, raw_word


def six(word):
    columns = (0, 2, 3, 4, 7, 8)
    return sum(((word >> column) & 1) << i for i, column in enumerate(columns))


class SeventhDyadicReadingTests(unittest.TestCase):
    def test_seven_and_ten_give_identical_answer_sets(self):
        resolved = [0, 0]
        for n in PANELS:
            six_answers, seven_answers, ten_answers = (defaultdict(set) for _ in range(3))
            cases = [(raw_word(n, bits), total) for bits, total in panel_states(n)]
            for word, total in cases:
                w = six(word)
                six_answers[w].add(total)
                seven_answers[w, word >> 9].add(total)
                ten_answers[word].add(total)
            for word, _ in cases:
                w = six(word)
                self.assertEqual(seven_answers[w, word >> 9], ten_answers[word])
                resolved[0] += len(six_answers[w]) == 1
                resolved[1] += len(seven_answers[w, word >> 9]) == 1
        self.assertEqual(resolved, [3968, 4000])

    def test_actual_new_reading_separates_one_case_in_an_ambiguous_word(self):
        rows = [direct(p, q) for p, q in ((5, 61), (19, 43), (29, 37))]
        self.assertEqual([r['panel'] for r in rows], [49, 49, 49])
        self.assertEqual([six(r['raw_word']) for r in rows], [17, 17, 17])
        self.assertEqual([r['raw_word'] >> 9 for r in rows], [0, 0, 1])
        self.assertEqual([r['signed_sum'] for r in rows], [66, 194, 66])
