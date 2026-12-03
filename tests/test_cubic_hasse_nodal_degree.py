"""Public-index finite differences of X²(X+1) on bounded integer examples."""
from math import comb, gcd, isqrt
import unittest


def public_differences(n, start=0):
    """Integer coefficient recurrence and Horner evaluation for tiny controls."""
    if not 3 <= n <= 2000 or n % 2 == 0:
        raise ValueError("the direct control covers odd inputs from 3 to 2,000")
    h = (n - 1) // 2
    cutoff = (isqrt(48 * n + 1) - 5) // 12
    coefficient = 1
    residues = [1]
    for j in range(h):
        numerator = coefficient * (h - j) * (2 * h + j + 1)
        coefficient, remainder = divmod(numerator, (j + 1) ** 2)
        assert not remainder
        residues.append(coefficient % n)
    values = []
    for c in range(start, start + cutoff + 1):
        value = residues[-1]
        for z in reversed(residues[:-1]):
            value = (value * c + z) % n
        values.append(value)
    differences = []
    while values:
        differences.append(values[0])
        values = [(right - left) % n for left, right in zip(values, values[1:])]
    return residues, differences


class NodalDegree(unittest.TestCase):
    def test_selected_integer_readings(self):
        for n, p, q in ((35, 5, 7), (77, 7, 11), (143, 11, 13), (1961, 37, 53)):
            for start in (0, 3):
                coefficients, diffs = public_differences(n, start)
                dp = min((q - 1) // 2, 2 * p - q)
                dq = min((p - 1) // 2, q - p)
                d = max(dp, dq)
                self.assertEqual(max(j for j, v in enumerate(diffs) if v), d)
                self.assertEqual(gcd(diffs[d], n),
                                 (p if dp < d else 1) * (q if dq < d else 1))
                support = {p * j for j in range(dp + 1)} | {q * j for j in range(dq + 1)}
                self.assertEqual({i for i, v in enumerate(coefficients) if v}, support)
                self.assertEqual(len(support), 1 + dp + dq)
                self.assertEqual(coefficients[1:p], [0] * (p - 1))
                self.assertEqual(dp == dq, 2 * q == 3 * p + 1)

    def test_multiply_the_translated_cubic(self):
        n = 15
        h = (n - 1) // 2
        for c in range(5):
            # ((X+c)^2*(X+c+1))^h, ordinary polynomial multiplication.
            cubic = [c * c * (c + 1), 3 * c * c + 2 * c, 3 * c + 1, 1]
            coefficients = [1]
            for _ in range(h):
                result = [0] * (len(coefficients) + 3)
                for i, a in enumerate(coefficients):
                    for j, b in enumerate(cubic):
                        result[i + j] += a * b
                coefficients = result
            _, differences = public_differences(n, c)
            self.assertEqual(differences[0], coefficients[2 * h] % n)

    def test_all_balanced_odd_prime_pairs_through_2000(self):
        def is_prime(v):
            return v >= 2 and all(v % d for d in range(2, isqrt(v) + 1))

        counts = [0, 0, 0]
        weighted_only = 0
        for p in range(3, isqrt(2000) + 1, 2):
            if not is_prime(p):
                continue
            for q in range(p + 2, min(2 * p, 2000 // p + 1), 2):
                if not is_prime(q):
                    continue
                n = p * q
                _, differences = public_differences(n)
                d = max(i for i, v in enumerate(differences) if v)
                terminal = gcd(n, differences[d])
                self.assertIn(terminal, (1, p, q))
                counts[(1, p, q).index(terminal)] += 1
                self.assertEqual(terminal == 1, 2 * q == 3 * p + 1)
                if 2 * d + 1 not in (p, q):
                    weighted_only += 1
                    self.assertEqual((d + isqrt(d**2 + 8 * n)) // 4, p)
        self.assertEqual((counts, weighted_only), ([5, 15, 22], 5))

    def test_one_pascal_entry(self):
        n = 1961
        k = (isqrt(n) - 1) // 2 * 2 + 1
        self.assertEqual((k, comb(n - 1, k) % n), (43, 52))
        self.assertEqual((comb(44, 13) % n, gcd(comb(44, 13), n)), (666, 37))


if __name__ == "__main__":
    unittest.main()
