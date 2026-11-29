"""Check width-32 parity decision trees independently of the Lean decoder."""

import unittest

from experiments.regulator_trace_controls import jacobi


def signed_sum(p, q):
    total = p + q
    return (total if total % 8 == 2 else -total) % 256


def rows_by_product():
    classes = {n: set() for n in range(1, 256, 8)}
    for p in range(1, 256, 2):
        for q in range(p, 256, 8):
            n = p * q
            word = tuple((j * n // 32 + j * p // 32 + j * q // 32) % 2 for j in range(32))
            classes[n % 256].add((word, signed_sum(p, q)))
    return classes


class AdaptiveByteReadingTests(unittest.TestCase):
    def test_adaptive_count_and_scan_frontier_in_every_class(self):
        seconds = {1: (2, 1), 9: (1, 2), 17: (2, 5), 25: (3, 2)}
        endpoints = {1: 3, 9: 4, 17: 5, 25: 3}
        for n, rows in rows_by_product().items():
            with self.subTest(product=n):
                self.assertEqual(len({s for _, s in rows}), 4)
                results = {}
                for word, answer in rows:
                    first = word[4]
                    second = word[seconds[n % 32][first]]
                    self.assertEqual(results.setdefault((first, second), answer), answer)
                self.assertEqual(len(results), 4)

                balanced = []
                for j in range(1, 32):
                    sizes = [len({s for word, s in rows if word[j] == b}) for b in (0, 1)]
                    if max(sizes) <= 2:
                        balanced.append(j)
                        self.assertTrue(all(word[j] == word[4] for word, _ in rows))
                self.assertEqual(balanced, [4, 12, 20, 28])

                endpoint = min(
                    j for j in range(1, 6)
                    if all(s == t or left[1:j + 1] != right[1:j + 1]
                           for left, s in rows for right, t in rows)
                )
                self.assertEqual(endpoint, endpoints[n % 32])

    def test_four_prime_products_in_the_same_public_class(self):
        cases = [(29, 53, 17, 1, 9, 82), (5, 461, 19, 1, 18, 210),
                 (7, 439, 34, 2, 23, 66), (17, 241, 20, 2, 8, 2)]
        for p, q, first, numerator, second, answer in cases:
            with self.subTest(factors=(p, q)):
                n = p * q
                self.assertEqual(n % 256, 1)
                prefix = sum(jacobi(t, n) for t in range(1, 4 * n // 32 + 1))
                self.assertEqual(prefix, first)
                self.assertEqual((2, 1)[prefix % 2], numerator)
                self.assertEqual(sum(jacobi(t, n) for t in range(1, numerator * n // 32 + 1)), second)
                self.assertEqual(signed_sum(p, q), answer)
