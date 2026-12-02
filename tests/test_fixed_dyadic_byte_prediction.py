import unittest

from experiments.fixed_dyadic_byte_prediction import scores


class FixedDyadicBytePredictionTests(unittest.TestCase):
    def test_one_sixteenth_is_sharp_on_byte_seventeen(self):
        self.assertEqual(list(scores(32, 256, 17)), [(1, 48, 128), (2, 64, 128)])

    def test_extra_public_bit_changes_the_conditional_score(self):
        self.assertEqual(next(scores(512, 256, 17)), (1, 136, 512))
        self.assertEqual(next(scores(512, 512, 17)), (1, 86, 256))
