import json
from pathlib import Path
import unittest

from experiments.regulator_trace_controls import report


class RegulatorTraceControls(unittest.TestCase):
    def test_two_class_numbers_with_the_same_rounded_reading(self):
        fixture = Path(__file__).resolve().parents[1] / "benchmarks" / "regulator-trace-controls.json"
        actual = report()
        self.assertEqual(actual, json.loads(fixture.read_text()))
        controls = actual["controls"]
        self.assertEqual({row["N_mod_16"] for row in controls}, {9})
        self.assertEqual({row["hR_nearest_tenth"] for row in controls}, {"15.3"})
        self.assertEqual([row["ordinary_class_number"] for row in controls], [2, 4])
        self.assertEqual([row["unit_norm"] for row in controls], [1, -1])
