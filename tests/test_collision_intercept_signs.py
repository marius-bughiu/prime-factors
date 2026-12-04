from math import gcd
import unittest

from experiments.projected_collision_rows import centered, compare


class CollisionInterceptSigns(unittest.TestCase):
    def test_signed_sum_requires_shifted_baby_index(self):
        n, m, cap, width = 25_283, 21, 4, 7
        j = 5
        lanes = [v for v in range(1, m) if gcd(v, m) == 1 and (v*v-j*j) % m == 0]
        rows, _, _ = compare(n, m, cap, lanes)
        intercepts = {}
        for v in lanes:
            a, w, t, _, _ = rows[v]
            _, b, _, _ = centered(n, m, v, width, (a, w))
            intercepts[v] = m*b-2*a*v
        period = m*m
        reference = min(lanes)
        parts = []
        for r in (3, 7):
            other = period//(r*r)
            piece = intercepts[reference]*other*pow(other, -1, r*r)
            parts.append((piece+period//2) % period - period//2)
        signed = sum(c if (j-reference) % r == 0 else -c for c, r in zip(parts, (3, 7)))
        shift, remainder = divmod(signed-intercepts[j], period)
        self.assertEqual((reference, parts, signed, intercepts[j], shift, remainder),
                         (2, [-196, 45], -241, 200, -1, 0))
        a, _, t, _, _ = rows[j]
        giant = pow(2, a+t*n+signed, n)
        baby = -1
        self.assertEqual(gcd(giant-pow(2, period*baby, n), n), 1)
        self.assertEqual(gcd(giant-pow(2, period*(baby+shift), n), n), 131)
        self.assertEqual(n//131, 193)
