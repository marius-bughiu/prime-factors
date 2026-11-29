import unittest

from experiments import periodic_wheel_controls as controls


class PeriodicWheelControlsTests(unittest.TestCase):
    def test_actual_cancellation_and_matched_residue_control(self):
        vanished = controls.signed_control(437)
        persisted = controls.signed_control(3713)
        self.assertEqual((3713-437) % (12*13), 0)
        self.assertEqual(vanished['target_weight'], persisted['target_weight'])
        self.assertEqual(vanished['other_nonzero_core_count'], 109)
        self.assertEqual(vanished['positive_mass'], 73448)
        self.assertEqual(vanished['negative_mass'], -73448)
        self.assertEqual(vanished['net_other_composite_mass'], 0)
        self.assertEqual(persisted['net_other_composite_mass'], 1017524)
        for row in (vanished, persisted):
            predicted = (row['known_difference'] + row['target_weight']*row['target_sigma']
                         + row['net_other_composite_mass'])
            self.assertEqual(predicted, row['observed_difference'])

    def test_cutoff_changes_and_exact_prefix(self):
        row = controls.cutoff_control()
        self.assertEqual(row['nearest_core'], 41509)
        self.assertEqual([cut['identical_core_count'] for cut in row['cuts']], [1, 0, 0, 9, 9])
        self.assertEqual(row['changed_folded_rows'], [199])
        self.assertEqual(row['prefix_difference'], 199+211)
        # Direct ordered pairs also cover exact squares and a changing diagonal.
        for d in range(1, 101):
            direct = sum(a for a in range(2, d+1) for _ in range(2, d//a+1))
            self.assertEqual(controls.unit_prefix(d), direct)
