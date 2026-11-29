import unittest
from math import isqrt
from unittest.mock import patch

from experiments import two_chart_circle as circle


class TwoChartCircleTests(unittest.TestCase):
    def test_every_partition_on_small_disks(self):
        # Check all three regions separately for every legal choice of B,
        # including the endpoints and the cutoff beside the diagonal.
        for d in range(257):
            r, h, cmax = isqrt(d), isqrt(d//2), isqrt(2*d)
            disk = [(a, b) for b in range(1, r + 1) for a in range(1, b)
                    if a*a + b*b <= d]
            for b in range(h, r + 1):
                a = isqrt(d - b*b)
                k = a + b
                expected = (
                    sum(y <= b and x + y <= k for x, y in disk),
                    sum(y > b for x, y in disk),
                    sum(y <= b and x + y > k for x, y in disk))
                self.assertEqual(circle.parts(d, r, cmax, b, a), expected, (d, b))

    def test_optimal_support_and_complete_disk(self):
        limit = 4096
        shell = [0] * (limit + 1)
        for b in range(1, isqrt(limit) + 1):
            for a in range(1, b):
                n = a*a + b*b
                if n <= limit:
                    shell[n] += 1
        count = 0
        for d, jump in enumerate(shell):
            count += jump
            r, h = isqrt(d), isqrt(d//2)
            b, a = circle.support(d, r)
            best = max(2*j + isqrt(d - j*j) for j in range(h, r + 1))
            self.assertLessEqual(h, b)
            self.assertLessEqual(b, r)
            self.assertEqual(2*b + a, best)
            self.assertEqual(circle.two_chart(d), count, d)

    def test_integer_square_root_accounting(self):
        # Count actual calls, including setup and empty tails.
        for d in (0, 1, 65, 1105, 2**20 - 17):
            row = circle.control(d)
            with patch.object(circle, 'isqrt', wraps=isqrt) as roots:
                self.assertEqual(str(circle.two_chart(d)), row['wedge'])
            self.assertEqual(roots.call_count, row['two_chart_setup_roots'] + row['two_chart_scan_roots'])


if __name__ == '__main__':
    unittest.main()
