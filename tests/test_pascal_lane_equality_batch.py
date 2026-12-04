"""Verify square-ending equality batches against direct Pascal decisions."""
from math import gcd, isqrt
import unittest


def roots(width, ending):
    survivors = [0]
    modulus = 1
    for _ in range(width):
        survivors = [x for a in survivors for x in (a, a+modulus)
                     if (x*x-ending) % (2*modulus) == 0]
        modulus *= 2
    return survivors


def evaluate(n, width, ending):
    low, high = isqrt(n//2)+1, isqrt(n)
    m = 1 << width
    leaves = [u for a in roots(width, ending)
              for u in range(low+(a-low) % m, high+1, m)]
    value = 1
    for u in leaves:
        value = value*u % n
    return sorted(leaves), gcd(n, value)


def pascal_mask(n):
    word, coefficient = [], 1
    for k in range(n):
        word.append(gcd(n, coefficient) != 1)
        coefficient = coefficient*(n-1-k)//(k+1)
    return word


class PascalLaneEqualityBatchTests(unittest.TestCase):
    def test_bounded_roots_and_exact_public_parities(self):
        for width in range(1, 8):
            m = 1 << width
            for ending in range(1, m, 2):
                actual = roots(width, ending)
                self.assertEqual(sorted(actual), [x for x in range(m) if x*x % m == ending])
                self.assertLessEqual(len(actual), 4)
        for p, q in ((3, 5), (11, 19), (17, 23), (23, 31)):
            n = p*q
            word = pascal_mask(n)
            for width in range(1, 7):
                m = 1 << width
                for ending in range(1, m, 2):
                    leaves, result = evaluate(n, width, ending)
                    reference = [u for u in range(isqrt(n//2)+1, isqrt(n)+1) if u*u % m == ending]
                    self.assertEqual(leaves, reference)
                    observed = (sum(word[ending-1::m])+sum(word[ending::m])) % 2
                    self.assertEqual(result, p if observed else 1)

    def test_cost_of_starting_with_only_the_product(self):
        n = 34717
        word = pascal_mask(n)
        self.assertEqual((isqrt(n//2)+1, isqrt(n)), (132, 186))
        ending, tested, results = 1, set(), []
        for width in range(4, 8):
            m = 1 << width
            leaves, factor = evaluate(n, width, ending)
            self.assertTrue(tested.isdisjoint(leaves))
            tested.update(leaves)
            lanes = word[ending-1::m], word[ending::m]
            self.assertEqual((sum(lanes[0])+sum(lanes[1])) % 2, int(factor != 1))
            results.append((width, ending, len(leaves), factor, len(lanes[0])+len(lanes[1])))
            if factor != 1:
                break
            ending += m//2
        self.assertEqual(results, [(4, 1, 14, 1, 4340), (5, 9, 6, 1, 2170),
                                   (6, 25, 3, 1, 1086), (7, 57, 2, 149, 542)])
        self.assertEqual((len(tested), sum(x[4] for x in results)), (25, 8138))
        self.assertEqual(list(range(133, 150, 2))[-1], 149)
        self.assertEqual(len(range(133, 150, 2)), 9)
        # A supplied correct eight-bit clue is priced separately.
        self.assertEqual(evaluate(n, 8, 185), ([149], 149))
        self.assertEqual(149*233, n)


if __name__ == "__main__":
    unittest.main()
