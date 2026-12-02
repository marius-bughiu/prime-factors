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
