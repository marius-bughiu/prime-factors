"""Small controls for CM coordinate content in nonreduced algebras."""

from math import comb, gcd
import unittest

from test_cubic_hasse_content import translated_coefficients
from test_cubic_hasse_quadratic_cm import local_hasse, mul, translated_values


class ClassPolynomialContentTests(unittest.TestCase):
    def test_squaring_repairs_the_repeated_root_at_thirteen(self):
        n = 221
        rows = translated_values(n)
        squared = [mul(x, x, n) for x in rows]
        self.assertEqual(len(rows), 9)
        self.assertEqual(rows[:3], [(2, 127), (174, 181), (144, 57)])
        self.assertEqual(squared[:3], [(91, 169), (117, 130), (182, 104)])
        self.assertEqual(gcd(n, *(v for row in rows for v in row)), 1)
        self.assertEqual(gcd(n, *(v for row in squared for v in row)), 13)
        self.assertEqual(local_hasse(13), (1, 5))
        self.assertEqual(mul((1, 5), (1, 5), 13), (0, 0))

    def test_the_generic_special_j_model_loses_smoothness(self):
        # H_-3(T)=T. Its generic short equation degenerates to X³.
        n = 35
        self.assertEqual(gcd(n, *translated_coefficients(0, 0, n)), 35)
        self.assertEqual(gcd(n, *translated_coefficients(0, 1, n)), 5)

    def test_rank_three_cm_local_readings(self):
        # Constant-first coefficients of H_-23. Its two evaluations at 0,
        # 1728 explicitly verify nonsingularity of the short model here.
        h = (12771880859375, -5151296875, 3491750, 1)
        for p, inert in ((29, False), (37, True), (71, False)):
            self.assertEqual(gcd(p, h[0]*sum(c*1728**i for i, c in enumerate(h))), 1)
            self.assertEqual(pow(-23, (p-1)//2, p) == p-1, inert)

            def times(x, y):
                product = [0]*5
                for i, xi in enumerate(x):
                    for j, yj in enumerate(y):
                        product[i+j] += xi*yj
                for i in (4, 3):
                    for j in range(3):
                        product[i-3+j] -= product[i]*h[j]
                return tuple(c % p for c in product[:3])

            def powers(z, n):
                values = [(1, 0, 0)]
                for _ in range(n):
                    values.append(times(values[-1], z))
                return values

            j = (0, 1, 0)
            delta = (1728, -1, 0)
            t = times(j, delta)
            a = times((3, 0, 0), t)
            b = times((2, 0, 0), times(t, delta))
            e = (p-1)//2
            ap, bp = powers(a, e), powers(b, e)
            own = [0, 0, 0]
            for i in range((e+1)//2, 2*e//3+1):
                k = 2*e-3*i
                term = times(ap[k], bp[e-i-k])
                scale = comb(e, i)*comb(e-i, k)
                own = [(c+v*scale) % p for c, v in zip(own, term)]
            self.assertEqual(times(own, times(own, own)) == (0, 0, 0), inert)


if __name__ == "__main__":
    unittest.main()
