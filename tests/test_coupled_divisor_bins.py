import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations
from unittest.mock import patch

from experiments import coupled_divisor_bins as coupled
from experiments import divisor_alias_interval as fourier


def independent_rows(n, m, divisors):
    rows = [Counter() for _ in range(m)]
    for degree in range(2, 4*n+1):
        core = degree
        for p in (2, 3):
            while core % p == 0:
                core //= p
        if core == n or (core > 1 and len(divisors[core]) > 2):
            rows[degree % m][core] += sum(divisors[degree//core])
    return rows


def has_pair(rows, n):
    for a, b in combinations(rows, 2):
        if not (a[n] or b[n]):
            continue
        common = (a.keys() & b.keys()) - {n}
        if not common:
            continue
        first = min(common)
        # A nonzero 2x2 determinant with the target and zero minors for all nuisances.
        if a[first]*b[n] == b[first]*a[n]:
            continue
        if all(a[first]*b[t] == b[first]*a[t] for t in (a.keys() | b.keys()) - {n}):
            return True
    return False


class CoupledDivisorBinTests(unittest.TestCase):
    def test_matching_signatures_handle_two_target_rows_and_zero_gain(self):
        rows = [Counter({25: 2, 11: 1}), Counter({25: 4, 11: 2}),
                Counter({25: 6, 11: 4}), Counter({25: 3, 49: 1}), Counter({25: 3})]
        work = Counter()
        choices = list(coupled.paired_choices(11, len(rows), rows, [0]*len(rows), work))
        by_pair = {choice.residues: choice for choice in choices}
        self.assertEqual(len(by_pair), len(choices))
        self.assertEqual(set(by_pair), {(0, 2), (1, 2), (0, 4), (1, 4), (2, 4)})
        self.assertEqual(by_pair[0, 2].weights, (-3, 1))
        self.assertEqual(by_pair[1, 2].weights, (-3, 2))
        self.assertEqual(work['matching_pairs_examined'], 6)

    def test_first_periods_against_independent_minors_and_divisor_lists(self):
        for n, single, pair in ((35, 9, 18), (221, 95, 70), (323, 165, 120)):
            with self.subTest(n=n):
                divisors = [[] for _ in range(4*n+1)]
                for d in range(1, 4*n+1):
                    for j in range(d, 4*n+1, d):
                        divisors[j].append(d)
                for m in range(1, max(pair, single)+1):
                    rows = independent_rows(n, m, divisors)
                    if m <= pair:
                        self.assertEqual(has_pair(rows, n), m == pair)
                    if m <= single:
                        self.assertEqual(any(row.keys() == {n} for row in rows), m == single)
                terms, _ = coupled.prepare(n)
                for mode, expected in ((False, single), (True, pair)):
                    result, _, work = coupled.search(n, terms, mode, expected)
                    self.assertEqual((result.period, work['periods']), (expected, expected))
                    self.assertEqual(work['degree_mod_classifications'], expected*(4*n-1))

    def test_symbolic_cancellation_does_not_query_target_or_canceled_cores(self):
        with patch.object(coupled, 'is_prime', wraps=coupled.is_prime) as classifier:
            terms, _ = coupled.prepare(323)
            self.assertNotIn(323, [call.args[0] for call in classifier.call_args_list])
            selected, equations, _ = coupled.search(323, terms, True, 120)
            self.assertEqual(equations, [dict(residue=18, constant=3286, sigma={'143': 12, '203': 12}),
                                         dict(residue=92, constant=1071, sigma={'143': 7, '203': 7, '323': 7})])
            classifier.reset_mock()
            certificate = coupled.certify(323, selected)
            self.assertEqual(certificate['canceled_without_query'], [23, 83, 143, 203])
            tested = [call.args[0] for call in classifier.call_args_list]
            self.assertEqual(tested, certificate['verified_prime_cores'])
            self.assertTrue(set(tested).isdisjoint({23, 83, 143, 203, 323}))
        damaged = coupled.GridChoice(120, (18, 92), (-7, 11), 77, selected.intercept)
        with self.assertRaisesRegex(ArithmeticError, 'Uncanceled composite'):
            coupled.certify(323, damaged)

    def test_precombined_readings_agree_with_two_separate_direct_sums(self):
        n = 35
        terms, _ = coupled.prepare(n)
        choice, _, _ = coupled.search(n, terms, True, 18)
        bins, _ = coupled.histogram(n, choice.period)
        row = coupled.projected_readings(n, choice, bins)
        independent = [fourier.grid_centers(n, choice.period, -r)[0] for r in choice.residues]
        centers = [sum(w*x for w, x in zip(choice.weights, obs))/choice.norm for obs in zip(*independent)]
        rounded, _ = fourier.quantize(centers, 0, 1)
        mean = fourier.mirrored_mean(choice.period, rounded)
        self.assertEqual(Fraction(row['result']['sum_center']), (choice.norm*mean-choice.intercept)/choice.gain)
        with self.assertRaisesRegex(ArithmeticError, 'unique split'):
            coupled.read_sum(n, choice, rounded, 1000)

    def test_raw_phase_on_odd_and_even_periods(self):
        terms, _ = coupled.prepare(35)
        for mode in (False, True):
            choice, _, _ = coupled.search(35, terms, mode, 18)
            bins, _ = coupled.histogram(35, choice.period)
            row = coupled.raw_readings(35, choice, bins)
            work = row['work']
            self.assertEqual(work['raw_real_readings'] + work['raw_imaginary_readings'], choice.period)
            self.assertEqual(row['result']['even_interval'], [12, 12])
            self.assertLess(Fraction(row['result']['sum_radius']), 1)

    def test_earlier_budget_and_invalid_public_input(self):
        terms, _ = coupled.prepare(35)
        self.assertIsNone(coupled.search(35, terms, True, 17)[0])
        with self.assertRaisesRegex(ValueError, 'coprime'):
            coupled.prepare(39)
