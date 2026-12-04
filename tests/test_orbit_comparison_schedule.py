"""Direct histories and exhaustive comparison menus for bounded tail/cycle shapes."""

from itertools import combinations
from math import gcd
import unittest


def all_pairs(horizon):
    return [(i, j) for j in range(1, horizon+1) for i in range(j)]


def schedule(horizon, tail_bound):
    m = min(tail_bound, horizon)
    n = horizon-m
    cells = {(i, j) for i, j in all_pairs(horizon)
             if i < m and 2*(j-i) > horizon-i}
    return cells | {(horizon-d, horizon) for d in range(n//3+1, n+1)}


def optimum(horizon, tail_bound):
    m = min(horizon, tail_bound)
    n = horizon-m
    return sum((horizon-i+1)//2 for i in range(m)) + n-n//3


def history(tail, period, horizon):
    result, current = [], 0
    for _ in range(horizon+1):
        result.append(current)
        current += 1
        if current == tail+period:
            current = tail
    return result


def signatures(horizon, tail_bound, cells):
    seen = set()
    for tail in range(tail_bound+1):
        for period in range(1, horizon+2):
            orbit = history(tail, period, horizon)
            seen.add(sum(1 << bit for bit, (i, j) in enumerate(cells) if orbit[i] == orbit[j]))
    return seen


class OrbitComparisonScheduleTests(unittest.TestCase):
    def test_exact_information_for_every_small_tail_bound(self):
        for t in range(13):
            pairs = all_pairs(t)
            for m in range(t+3):
                selected = schedule(t, m)
                mask = sum(1 << bit for bit, cell in enumerate(pairs) if cell in selected)
                labels = signatures(t, m, pairs)
                self.assertEqual(len(selected), optimum(t, m))
                self.assertEqual(len({label & mask for label in labels}), len(labels), (t, m))

    def test_no_smaller_menu_works_bruteforce(self):
        for t in range(1, 6):
            pairs = all_pairs(t)
            for m in range(t+1):
                labels = signatures(t, m, pairs)
                differences = {a ^ b for a, b in combinations(labels, 2)}
                best = optimum(t, m)
                # A separating smaller menu could always be extended to size best-1.
                for cells in combinations(range(len(pairs)), best-1):
                    mask = sum(1 << bit for bit in cells)
                    self.assertTrue(any(d & mask == 0 for d in differences), (t, m, cells))
                if m == t:
                    forced = {pairs[d.bit_length()-1] for d in differences if d & (d-1) == 0}
                    self.assertEqual(forced, schedule(t, t))

    def test_orbit_where_the_doubled_indices_miss_forever(self):
        p, q, seed = 43, 61, 6
        n = p*q
        trace = [seed]
        for _ in range(36):
            trace.append((trace[-1]**2-2) % n)
        self.assertEqual(trace[:7], [6, 34, 1154, 1853, 100, 2129, 95])
        for prime, expected in ((p, (2, 5)), (q, (1, 5))):
            visited = {}
            x = seed
            while x not in visited:
                visited[x] = len(visited)
                x = (x*x-2) % prime
            self.assertEqual((visited[x], len(visited)-visited[x]), expected)
        for j in range(1, 19):
            self.assertEqual(gcd(trace[2*j]-trace[j], n), n if j % 5 == 0 else 1)
        selected = schedule(6, 2)
        self.assertEqual((len(selected), len(all_pairs(6))), (9, 21))
        self.assertEqual({(i, j) for i, j in selected if 1 < gcd(trace[j]-trace[i], n) < n},
                         {(1, 6)})
        self.assertEqual(gcd(trace[6]-trace[1], n), 61)


if __name__ == "__main__":
    unittest.main()
