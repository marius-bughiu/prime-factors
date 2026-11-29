import unittest
from unittest.mock import patch

from experiments import ordered_jacobi_moment_rows as experiment
from experiments.regulator_trace_controls import jacobi


class OrderedJacobiTests(unittest.TestCase):
    def test_exact_rows_including_both_halves(self):
        for n, u in ((33, 8), (153, 64), (33, 256)):
            checkpoints = []
            experiment.ordered_rows(n, u, (0, 2), lambda j, s: checkpoints.append((j, s)))
            self.assertEqual(len(checkpoints), u//4)
            self.assertEqual({min(j, u-j) for j, _ in checkpoints}, set(range(1, u//2, 2)))
            for j, prefix in checkpoints:
                literal = sum(t*jacobi(j+u*t, n) for t in range(n))
                self.assertEqual(n*prefix, literal)

    def test_no_repeated_calls_with_empty_intervals(self):
        with patch.object(experiment, "jacobi", wraps=jacobi) as counted:
            values, work = experiment.ordered_rows(33, 256, (0, 2))
        self.assertEqual([call.args[0] for call in counted.call_args_list], list(range(1, 17)))
        self.assertEqual(work["jacobi_calls"], counted.call_count)
        self.assertEqual((work["intervals"], work["nonempty_intervals"]), (64, 16))
        self.assertEqual(values, [[4, 8], [116, 216]])

    def test_quarter_scan_stops_before_the_first_unneeded_symbol(self):
        with patch.object(experiment, "jacobi", wraps=jacobi) as counted:
            values, work = experiment.quarter_rows(33, 256, (0, 2))
        self.assertEqual([call.args[0] for call in counted.call_args_list], list(range(1, 9)))
        self.assertEqual(work["jacobi_calls"], counted.call_count)
        self.assertEqual((work["intervals"], work["inferred_prefixes"]), (64, 63))
        self.assertEqual(values, [[4, 8], [116, 216]])

    def test_both_rounded_endpoints_move_by_a_nonzero_symbol(self):
        tame = [jacobi(s, 33) for s in range(33)]
        self.assertEqual(experiment.check_rounding(33, 8, tame),
                         {"paired_ceiling_carries": 1, "with_nonzero_symbol": 1})
        prefix = lambda x: sum(tame[:x])
        self.assertEqual((prefix(4)-prefix(8), prefix(5)-prefix(9)), (1, 1))
        self.assertEqual(prefix(13), 1)

    def test_transpose_for_independent_prefixes_and_isolated_coefficients(self):
        for bits in range(3, 10):
            u = 1 << bits
            # Recover the linear map for a completely unconstrained vector of lower prefixes.
            lower = [0] + [(j**3 % 37)-18 for j in range(1, u//4+1)]
            prefixes = lower + [0]*(u//4-1)
            for r in sorted(range(u//4+1, u//2), key=lambda k: -(k & -k)):
                prefixes[r] = prefixes[u//2-r]-prefixes[u-2*r]
            # An isolated odd weight exercises its full path even when neighboring
            # character-weighted sums would cancel.
            for odd_label in range(1, u//2, 2):
                total = 0
                for j, prefix in enumerate(lower[1:], 1):
                    labels = (j, u//2-j) if j < u//4 else (j,)
                    for label in labels:
                        source, steps = experiment.odd_source(u, label)
                        if source == odd_label:
                            total += (-1)**steps * prefix
                self.assertEqual(total, prefixes[odd_label])
            with patch.object(experiment, "jacobi", wraps=jacobi) as counted:
                values, work = experiment.streaming_quarter_rows(33, u, (0, 2, 12))
            self.assertEqual(values, experiment.ordered_rows(33, u, (0, 2, 12))[0])
            self.assertEqual(counted.call_count, 8)
            self.assertEqual(work["parent_steps"], u//2-bits)
            self.assertEqual(work["coefficient_terms"], u//2-1)
            self.assertEqual(work["stored_prefixes"], 1)

    def test_input_hypotheses(self):
        for n, u, orders in ((1, 8, (0,)), (9, 8, (0,)), (35, 16, (2,)),
                             (33, 12, (2,)), (33, 4, (0,)), (33, 16, (3,))):
            with self.assertRaises(ValueError):
                experiment.ordered_rows(n, u, orders)
