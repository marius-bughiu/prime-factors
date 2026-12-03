"""Small signed-parameter menus and arithmetic checks on the full-width count."""

from itertools import combinations, product
from math import gcd, isqrt
import unittest

from experiments.mixed_ratio_heights import jacobi


def lucas_mod(trace, norm, index, modulus):
    current, following = 0, 1
    for bit in bin(index)[2:]:
        even = current*(2*following-trace*current) % modulus
        odd = (following*following - norm*current*current) % modulus
        if bit == "0":
            current, following = even, odd
        else:
            current, following = odd, (trace*odd-norm*even) % modulus
    return current


def regular(p, q):
    return p != 0 and q != 0 and all(p*p != k*q for k in (1, 2, 3, 4))


def census(height):
    menu = [(p,q) for p,q in product(range(-height,height+1),repeat=2) if regular(p,q)]
    primes = [p for p in range(32,64) if all(p%d for d in range(2,isqrt(p)+1))]
    inputs = passes = fixed = term_tests = 0
    for a,b in combinations(primes,2):
        n = a*b
        if n.bit_length() != 12:
            continue
        inputs += 1
        found = False
        for p,q in menu:
            d = p*p-4*q
            sp,sq = jacobi(d,a),jacobi(d,b)
            small = gcd(a-sp,b-sq)
            if gcd(q*d,n) != 1:
                raise ValueError("the census range must avoid ramified parameters")
            hit = lucas_mod(p,q,n-sp*sq,n) == 0
            if (lucas_mod(p,q,small,n) == 0) != hit:
                raise AssertionError((n,p,q,small))
            term_tests += 1
            found |= hit
        passes += found
        fixed += lucas_mod(3,1,n-jacobi(5,n),n)==0
    return len(menu),inputs,passes,fixed,term_tests


class VariableLucasHeight(unittest.TestCase):
    def test_doubling_against_integer_recurrence(self):
        for p,q in product(range(-4,5),repeat=2):
            u,v = 0,1
            for j in range(24):
                self.assertEqual(lucas_mod(p,q,j,899),u % 899)
                if j and regular(p,q):
                    self.assertNotEqual(u,0)
                u,v = v,p*v-q*u

    def test_small_whole_menu(self):
        self.assertEqual(census(3), (28, 14, 2, 0, 392))

    def test_cutoffs_and_population_denominator(self):
        x = 2**1023
        for b,t,k in ((8,511,482),(64,482,452),(128,449,420),(256,385,355),(511,256,227)):
            cutoff = 2**t
            count = (2*2**b+1)**2 * cutoff * (((b+1)*cutoff)//1023)**2
            numerator = cutoff*count + 4*(2*x)**2
            self.assertLessEqual(21000000*2**k*numerator, cutoff*x*x)
            self.assertGreater(21000000*2**(k+1)*numerator, cutoff*x*x)
