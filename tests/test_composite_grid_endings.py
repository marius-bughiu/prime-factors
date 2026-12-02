from collections import defaultdict
from math import gcd
import unittest

from experiments.regulator_trace_controls import jacobi


class CompositeGridEndingsTests(unittest.TestCase):
    def test_exact_cardinalities_for_squarefree_and_repeated_prime_widths(self):
        for width, distinct_primes in [(9, 1), (15, 2), (45, 2), (63, 2), (105, 3), (315, 3)]:
            units = [a for a in range(1, width) if gcd(a, width) == 1]
            columns = {a: sum((j * a % width % 2) << j for j in range(1, width // 2 + 1))
                       for a in units}
            groups = defaultdict(list)
            for a in units:
                for b in units:
                    groups[a*b % width, columns[a] ^ columns[b]].append((a, b))
            for rows in groups.values():
                a, b = rows[0]
                if a == b or (a + b) % width == 0:
                    self.assertEqual(len(rows), 2**distinct_primes)
                else:
                    self.assertEqual(set(rows), {(a, b), (b, a), (width-a, width-b), (width-b, width-a)})

    def test_overlapping_grids_align_the_four_signed_endings(self):
        grids = (5, 7, 11, 35, 55, 65, 143, 385)
        for n, expected in [
            (167137, {12, 36, 349, 373}),
            (168821, {16, 19, 36, 71, 314, 349, 366, 369}),
        ]:
            endpoints = {d: [j * n // d for j in range(1, d // 2 + 1)] for d in grids}
            cumulative = {}
            total = previous = 0
            for end in sorted(set().union(*endpoints.values())):
                total += sum(jacobi(x, n) for x in range(previous + 1, end + 1))
                cumulative[end] = total % 2
                previous = end

            # Derive local candidate sets from the public product and actual readings.
            candidates = {}
            for d, ends in endpoints.items():
                word = [cumulative[end] ^ (end % 2) for end in ends]
                candidates[d] = set()
                for a in range(1, d):
                    if gcd(a, d) != 1:
                        continue
                    b = n * pow(a, -1, d) % d
                    predicted = [((j*a % d) + (j*b % d)) % 2
                                 for j in range(1, d // 2 + 1)]
                    if predicted == word:
                        candidates[d].add(a)

            def combined(widths, period=385):
                return {x for x in range(period)
                        if all(x % d in candidates[d] for d in widths)}

            self.assertEqual(combined((35, 55)), expected)
            self.assertEqual(len(set(endpoints[35]) | set(endpoints[55])), 42)
            if n == 167137:
                chain = (35, 65, 143)
                self.assertEqual(combined(chain, 5005), {397, 421, 4584, 4608})
                self.assertEqual(len(set().union(*(endpoints[d] for d in chain))), 112)
            self.assertEqual(len(combined((5, 7, 11))), 64 if n == 167137 else 32)
            self.assertEqual(candidates[385], expected if n == 167137 else {16, 36, 349, 369})

    def test_different_unsigned_diagonals_give_identical_actual_readings(self):
        def prefix_word(n):
            bits, total, last = [], 0, 0
            for j in range(1, 53):
                end = j*n//105
                total += sum(jacobi(x, n) for x in range(last + 1, end + 1))
                bits.append(total % 2)
                last = end
            return bits

        left, right = 211 * 421, 29 * 239
        self.assertEqual((left % 210, right % 210), (1, 1))
        self.assertEqual(prefix_word(left), prefix_word(right))
        self.assertNotIn(29, (1, 104))
