from fractions import Fraction
import unittest

from experiments.even_moment_pair_bounds import bernoulli_numbers, menus, native_values, progression_weights
from experiments.regulator_trace_controls import jacobi


class EvenMomentTests(unittest.TestCase):
    def test_native_bernoulli_against_quarter_euler_formulas_at_nonzero_orders(self):
        b = bernoulli_numbers(7)
        self.assertEqual(b, [1,Fraction(-1,2),Fraction(1,6),0,Fraction(-1,30),0,Fraction(1,42),0])
        n = 33
        tame = [jacobi(a,n) for a in range(n)]
        values = []
        for dyadic in (4,8):
            expected = {2:0,6:0}
            m = dyadic*n//2
            negatives = (3,7) if dyadic == 4 else (5,7)
            for a in range(1,m//2,2):
                sign = tame[a % n] * (-1 if a % 8 in negatives else 1)
                expected[2] += sign*(a*a-m*a)
                expected[6] += sign*(a**6-3*m*a**5+5*m**3*a**3-3*m**5*a)
            actual, _ = native_values(n,dyadic,tame,(2,6),b)
            self.assertEqual(actual,expected)
            values.append(actual[6]-actual[2])
        # Compute every weight independently by indexing j+Tt directly.
        t = 128
        weights = [sum(i*jacobi(j+t*i,n) for i in range(n)) for j in range(1,t,2)]
        self.assertEqual(weights,progression_weights(n,t,tame))
        for difference, menu in zip(values,menus(weights,2,6)):
            self.assertEqual((n*difference+menu)%t,0)


if __name__ == '__main__':
    unittest.main()
