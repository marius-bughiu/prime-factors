import unittest

from experiments.projected_collision_rows import bracketing_rows, centered, compare


class ProjectedCollisionRows(unittest.TestCase):
    def test_signed_convergents_and_exact_remainder(self):
        for limit, first, following in ((4, (3, 8), (5, -1)), (12, (5, -1), (43, 0)),
                                        (43, (43, 0), None)):
            chosen, next_row, _ = bracketing_rows(17, 43, limit)
            self.assertEqual((chosen, next_row), (first, following))

    def test_tied_small_residuals_can_separate_in_the_full_problem(self):
        # Both signed lifts are possible because 2K exceeds the modulus.
        n, m, cap, j = 221, 7, 4, 1
        s = j*j*pow(n, -1, m) % m
        values = [(a, t, abs(n*t-a*j*j)) for a in range(1, cap+1)
                  for t in (a*s % m, a*s % m-m) if abs(t) == 1]
        self.assertEqual(values, [(3, -1, 224), (4, 1, 217)])
        with self.assertRaises(ValueError):
            compare(n, m, cap, [j])

    def test_size_margin_is_needed(self):
        n, m, j, cap = 35, 11, 4, 4
        s = j*j*pow(n, -1, m) % m
        self.assertEqual(bracketing_rows(s, m, cap)[0], (4, -1))
        self.assertLess(abs(n*2-3*j*j), abs(-n-4*j*j))
        self.assertEqual((3*s-2) % m, 0)

    def test_projected_and_full_norms_can_order_directions_differently(self):
        n, m, j, x = 143, 7, 3, 2
        direction = j*j + (m*x)**2
        def norms(a, t):
            w = (t*n-a*j*j)//m
            a, b, c, _ = centered(n, m, j, x, (a, w))
            return x*x*w*w+direction*a*a*x**4, c*c+(b*x)**2+(a*x*x)**2
        self.assertEqual(norms(2, -1), (15236, 104))
        self.assertEqual(norms(1, 3), (17680, 101))
