"""Integer Smith invariants and explicit lifts, starting from the actual Pascal mask."""

from itertools import combinations
from math import comb, gcd, isqrt
import unittest


def pascal_mask(n):
    return [int(gcd(comb(n-1, k), n) == 1) for k in range(n)]


def circulant(mask):
    return [[mask[(i-j) % len(mask)] for j in range(len(mask))] for i in range(len(mask))]


def smith_diagonal(matrix):
    """Use only integral row/column swaps, additions, and sign changes."""
    a = [row[:] for row in matrix]
    n = len(a)
    for k in range(n):
        positions = ((i, j) for i in range(k, n) for j in range(k, n) if a[i][j])
        entry = min(positions, key=lambda ij: abs(a[ij[0]][ij[1]]), default=None)
        if entry is None:
            break
        i, j = entry
        a[k], a[i] = a[i], a[k]
        for row in a:
            row[k], row[j] = row[j], row[k]

        while True:
            i = next((i for i in range(k+1, n) if a[i][k]), None)
            if i is not None:
                quotient, remainder = divmod(a[i][k], a[k][k])
                a[i] = [x - quotient*y for x, y in zip(a[i], a[k])]
                if remainder:
                    a[k], a[i] = a[i], a[k]
                continue
            j = next((j for j in range(k+1, n) if a[k][j]), None)
            if j is not None:
                quotient, remainder = divmod(a[k][j], a[k][k])
                for row in a:
                    row[j] -= quotient*row[k]
                    if remainder:
                        row[k], row[j] = row[j], row[k]
                continue
            # A pivot must also divide the untouched submatrix. Mixing an
            # offending row into the pivot row allows another Euclidean step.
            i = next((i for i in range(k+1, n)
                      if any(a[i][j] % a[k][k] for j in range(k+1, n))), None)
            if i is None:
                break
            a[k] = [x+y for x, y in zip(a[k], a[i])]
        if a[k][k] < 0:
            a[k] = [-x for x in a[k]]

    assert all(a[i][j] == 0 for i in range(n) for j in range(n) if i != j)
    return [a[i][i] for i in range(n)]


def determinant(matrix):
    """Fraction-free elimination, with row swaps recorded in the sign."""
    a = [row[:] for row in matrix]
    sign = previous = 1
    for k in range(len(a)-1):
        pivot_row = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                numerator = pivot*a[i][j] - a[i][k]*a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = pivot
    return sign*a[-1][-1]


def cyclic(left, right):
    assert len(left) == len(right)
    n = len(left)
    return [sum(x*right[(k-i) % n] for i, x in enumerate(left)) for k in range(n)]


def projection(v, p, m):
    totals = [sum(v[i::p]) for i in range(p)]
    return tuple(s-totals[-1] for s in totals[:-1]), totals[-1] % m


class PascalIntegralCokernelTests(unittest.TestCase):
    def test_integer_smith_invariants_on_actual_pascal_rows(self):
        for p, q, m in [(2, 3, 2), (3, 5, 4), (5, 7, 4), (3, 17, 12), (5, 17, 8)]:
            n = p*q
            word = pascal_mask(n)
            self.assertEqual(sum(word), p*m)
            self.assertEqual(smith_diagonal(circulant(word)), [1]*(n-p) + [m] + [0]*(p-1))

    def test_balanced_torsion_supplies_the_gap(self):
        for p, q in [(2, 3), (3, 5), (5, 7), (7, 11)]:
            n = p*q
            nonunit = [s for s in smith_diagonal(circulant(pascal_mask(n))) if s > 1]
            self.assertEqual(nonunit, [2*(q-p)])
            gap = nonunit[0]//2
            total = isqrt(4*n+gap**2)
            self.assertEqual(((total-gap)//2, (total+gap)//2), (p, q))

    def test_equal_block_count_can_give_different_torsion(self):
        actual = pascal_mask(21)
        artificial = [int(i//3 in {0, 1, 3}) for i in range(21)]
        self.assertEqual([i for i in range(7) if actual[3*i]], [0, 3, 6])
        self.assertEqual(sum(actual), sum(artificial))
        self.assertEqual(smith_diagonal(circulant(actual)), [1]*18+[3, 0, 0])
        self.assertEqual(smith_diagonal(circulant(artificial)), [1]*10+[2]*8+[6, 0, 0])

    def test_all_minors_on_the_six_column_mask(self):
        a = circulant(pascal_mask(6))
        divisors = []
        for k in range(1, 7):
            divisor = 0
            subsets = list(combinations(range(6), k))
            for rows in subsets:
                for columns in subsets:
                    minor = [[a[i][j] for j in columns] for i in rows]
                    divisor = gcd(divisor, determinant(minor))
            divisors.append(divisor)
        self.assertEqual(divisors, [1, 1, 1, 1, 2, 0])

    def test_consecutive_minors_on_51(self):
        matrix = circulant(pascal_mask(51))
        # The 48th determinantal divisor divides both the minor of order 48
        # and every minor of order 49; these two values have gcd one.
        self.assertEqual([determinant([row[:k] for row in matrix[:k]]) for k in (48, 49)], [5, 12])

    def test_integer_lifts_and_projection_on_51(self):
        p, q, m = 3, 17, 12
        n = p*q
        word = pascal_mask(n)
        selected = [k for k in range(q) if word[p*k]]
        self.assertEqual(selected, [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16])
        beta = [int(j == 1 or j % 2 == 0) for j in range(q)]
        self.assertEqual(cyclic(word[::p], beta), [8]+[7]*(q-1))
        alpha = [m*x-7 for x in beta]
        self.assertEqual(cyclic(word[::p], alpha), [m]+[0]*(q-1))

        # In the full word these two identities give explicit integer
        # combinations of rotations realizing p-step differences and M*h.
        h = [int(i < p) for i in range(n)]
        lifted = [beta[i//p] if i % p == 0 else 0 for i in range(n)]
        difference = [lifted[(i-1) % n]-lifted[i] for i in range(n)]
        transfer = [int(i == p)-int(i == 0) for i in range(n)]
        self.assertEqual(cyclic(word, difference), transfer)
        lifted_alpha = [alpha[i//p] if i % p == 0 else 0 for i in range(n)]
        self.assertEqual(cyclic(word, lifted_alpha), [m*x for x in h])

        self.assertTrue(all(projection(column, p, m) == ((0, 0), 0) for column in zip(*circulant(word))))
        self.assertEqual(projection(transfer, p, m), ((0, 0), 0))
        self.assertEqual(projection([int(i == 0) for i in range(n)], p, m), ((1, 0), 0))
        self.assertEqual(projection([int(i == 1) for i in range(n)], p, m), ((0, 1), 0))
        self.assertEqual([projection([k*x for x in h], p, m) for k in range(m+1)],
                         [((0, 0), k % m) for k in range(m+1)])


if __name__ == '__main__':
    unittest.main()
