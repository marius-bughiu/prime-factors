"""Exact controls for short-remainder interval intersections at supplied endings."""

import unittest
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm


def intervals(x, d):
    n, m = x, d
    older, current = 1, 0
    table = []
    while m:
        quotient, remain = divmod(n, m)
        older, current = current, older + quotient * current
        n, m = m, remain
        u = min(current * x % d, -current * x % d)
        last = (d - 1) // (2*u) if u and gcd(current, u) == 1 else 0
        table.append((current, last))
    return table


def active(table, start):
    return {v for v, last in table if v <= start <= last}


class RationalScaleSweepTests(unittest.TestCase):
    def test_million_width(self):
        d = 1000003
        xs = (500008, 666669, 666673, 500002)
        tables = [intervals(x, d) for x in xs]
        self.assertEqual(list(map(len, tables)), [6, 4, 7, 4])
        starts = sorted({v for table in tables for v, end in table if v <= end and 6*v < d})
        self.assertEqual(starts, [1, 2, 3, 76923, 76924])
        complete = []
        for start in starts:
            hits = [active(table, start) for table in tables]
            self.assertTrue(all(len(hit) <= 1 for hit in hits))
            if all(hits):
                scale = lcm(*(next(iter(hit)) for hit in hits))
                if all(active(table, scale) == hit for table, hit in zip(tables, hits)):
                    complete.append((start, scale))
        self.assertEqual(complete, [(1, 1), (3, 6)])

    def test_complete_comparisons_against_all_scales(self):
        cases = 0
        different = 0
        for d in (7, 13, 19, 31, 47):
            tables = {x: intervals(x, d) for x in range(1, d)}
            for s in range(1, d // 2 + 1):
                labels = {x: Fraction(min(s*x % d, -s*x % d), s) for x in range(1, d)}
                short = [x for x, val in labels.items() if 2*s*val.numerator < d]
                by_product = {}
                for a, b in combinations_with_replacement(short, 2):
                    if (a, b) <= (d-b, d-a):
                        by_product.setdefault(a*b % d, []).append((a, b))
                for rows in by_product.values():
                    for first, second in combinations(rows, 2):
                        xs = (*first, *second)
                        wanted = [labels[x].denominator for x in xs]
                        start = max(wanted)
                        self.assertEqual([active(tables[x], start) for x in xs], [{v} for v in wanted])
                        scale = lcm(*wanted)
                        self.assertEqual(s % scale, 0)
                        cases += 1
                        different += start != scale
        self.assertEqual((cases, different), (6076, 28))


if __name__ == "__main__":
    unittest.main()
