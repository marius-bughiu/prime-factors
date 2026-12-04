"""Finite evaluation of binary coin splitting for the factor-sum square.

Run python3 -m experiments.binary_split_square. The digit table and Fermat
baseline receive the same public interval and congruence. Supplied primes,
direct interval scans and binomials are independent checks of this census.
"""
from bisect import bisect_right
from collections import Counter
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.signed_band_quadratic import partitions, square_readouts
from scripts.factor import primes_through, render_certificate, verify_file


def interval(n):
    """Bounds for R=p+q-2 when p<q<2p, adjusted to R ≡ n-1 (mod 4)."""
    low = 2 * (isqrt(n - 1) + 1) - 2
    high = isqrt((9 * n - 1) // 2) - 2
    return low + (n - 1 - low) % 4, high - (high - n + 1) % 4


def split_cost(m, r):
    return bin(r).count('1') + bin(m - r).count('1') - bin(m).count('1')


class BorrowTable:
    """Count bounded suffixes and unrank in increasing numeric order.

    At each bit we know the outgoing borrow and try a compatible incoming
    one. Both end borrows must be zero. Count one split per outgoing borrow.
    With the high digit fixed, incoming borrow zero means the lower suffix
    is at most the corresponding suffix of m; that branch comes first.
    """

    def __init__(self, m, low, high, budget):
        self.m = m
        self.low = low
        self.high = high
        self.work = Counter()
        self.start = (m.bit_length() - 1, 0, budget, True, True)
        self.counts = {}
        self.total = self._build_counts() if low <= high else 0

    def _children(self, bit, outgoing, left, at_low, at_high):
        m_digit = (self.m >> bit) & 1
        low_digit = (self.low >> bit) & 1
        high_digit = (self.high >> bit) & 1
        for digit in (0, 1):
            if at_low and digit < low_digit or at_high and digit > high_digit:
                continue
            if bit < 2 and digit != m_digit:
                continue
            for incoming in (0, 1):
                if (digit + incoming > m_digit) == outgoing:
                    yield digit, (bit - 1, incoming, left - outgoing,
                                  at_low and digit == low_digit,
                                  at_high and digit == high_digit)

    def _build_counts(self):
        """Visit reachable states once without a call frame for each input bit."""
        stack = [(self.start, None)]
        while stack:
            state, children = stack.pop()
            if state in self.counts:
                continue
            if children is not None:
                self.counts[state] = sum(self.counts[child] for child in children)
                continue
            bit, outgoing, left, _, _ = state
            self.work['dp_states'] += 1
            if bit < 0 or outgoing > left:
                self.counts[state] = int(bit < 0 and outgoing == 0)
                continue
            children = [child for _, child in self._children(*state)]
            self.work['dp_edges'] += len(children)
            stack.append((state, children))
            stack.extend((child, None) for child in children if child not in self.counts)
        return self.counts[self.start]

    def unrank(self, rank):
        if not 0 <= rank < self.total:
            raise IndexError(rank)
        word = 0
        state = self.start
        while state[0] >= 0:
            self.work['unrank_states'] += 1
            for digit, child in self._children(*state):
                self.work['unrank_edges'] += 1
                size = self.counts[child]
                if rank < size:
                    word = 2 * word + digit
                    state = child
                    break
                rank -= size
            else:
                raise AssertionError('rank absent from counted suffixes')
        return word

    def candidates(self):
        """Walk live prefixes in order, sharing work between adjacent candidates."""
        stack = [(self.start, 0)] if self.total else []
        while stack:
            state, prefix = stack.pop()
            self.work['prefix_visits'] += 1
            if state[0] < 0:
                yield prefix
                continue
            children = list(self._children(*state))
            self.work['prefix_edges'] += len(children)
            for digit, child in reversed(children):
                if self.counts[child]:
                    stack.append((child, 2 * prefix + digit))


def square(n, r):
    midpoint = (r + 2) // 2
    square_gap = midpoint * midpoint - n
    gap = isqrt(square_gap)
    if gap * gap == square_gap:
        return midpoint - gap, midpoint + gap
    return None


def trial(n, low, high, budget):
    table = BorrowTable(n - 1, low, high, budget)
    found = None
    work = table.work
    for rank in range(table.total):
        r = table.unrank(rank)
        work['candidate_isqrts'] += 1
        found = square(n, r)
        if found is not None:
            break
    # Interval endpoints each take one additional integer square root.
    work['window_isqrts'] = 2
    work['total_candidates'] = table.total
    work['products'] = 1
    work['hit_products'] = int(found is not None)
    if found:
        work['isqrts_on_hit_products'] = work['candidate_isqrts']
    search_work = work.copy()
    # Enumerating every rank is a control and is excluded from work counters.
    all_values = [table.unrank(i) for i in range(table.total)]
    return found, all_values, search_work


def fermat(n, low, high):
    for tests, r in enumerate(range(low, high + 1, 4), 1):
        result = square(n, r)
        if result is not None:
            return result, tests
    return None, (high - low) // 4 + 1


def direct_controls():
    # Rectangular ranges and endpoint ties exercise the backwards borrow.
    for m in range(1, 85):
        for low, high in ((0, m), (m // 3, 2 * m // 3), (m, m), (m, 0)):
            r_list = [r for r in range(low, high + 1) if r % 4 == m % 4]
            for r in r_list:
                value = comb(m, r)
                actual = (value & -value).bit_length() - 1
                limbs = [1 << i for i in range(1, 1 + m.bit_length())]
                borrows = sum(r % limb > m % limb for limb in limbs)
                assert actual == split_cost(m, r) == borrows
            for budget in range(3):
                table = BorrowTable(m, low, high, budget)
                actual = [table.unrank(i) for i in range(table.total)]
                assert actual == [r for r in r_list if split_cost(m, r) <= budget]
                assert list(table.candidates()) == actual


def split_witness(m, r):
    """Reverse ordinary additions of equal powers to display a shortest split path."""
    t = m - r
    bins = Counter(i for i in range(m.bit_length()) for part in (r, t) if (part >> i) & 1)
    splits = []
    for i in range(m.bit_length()):
        if bins[i] >= 2:
            bins[i] -= 2
            bins[i + 1] += 1
            splits.append(i + 1)
    assert all(v in (0, 1) for v in bins.values())
    assert sum(v << i for i, v in bins.items()) == m
    assert len(splits) == split_cost(m, r)
    return list(reversed(splits))


def canonical_checks(n):
    """Independent exhaustive prior masks for a selected small control."""
    signed = [pair for pair in partitions(n) if pair[0] < pair[1]]
    ordinary = [(0, 0)]
    for bit in range(n.bit_length()):
        if (n >> bit) & 1:
            power = 1 << bit
            ordinary += [(s + power, t) for s, t in ordinary] + [
                (s, t + power) for s, t in ordinary]
    ordinary = [(s, t) for s, t in ordinary if 0 < s < t]
    return {name: (len(options), sum(square_readouts(n, s, t) is not None
                                     for s, t in options))
            for name, options in [('ordinary', ordinary), ('signed_NAF', signed)]}


def census():
    hist = Counter()
    budget_runs = [Counter() for _ in range(3)]
    baseline = Counter()
    rows = []
    primes = primes_through(1023)
    for width in range(4, 11):
        cohort = [p for p in primes if p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            n = p * q
            if n.bit_length() != 2 * width:
                continue
            low, high = interval(n)
            factor_sum = p + q - 2
            needed = split_cost(n - 1, factor_sum)
            hist[needed] += 1
            expected, midpoint_tests = fermat(n, low, high)
            assert expected == (p, q)
            baseline['products'] += 1
            baseline['candidate_isqrts'] += midpoint_tests
            baseline['window_isqrts'] += 2
            baseline['total_candidates'] += (high - low) // 4 + 1
            for budget, totals in enumerate(budget_runs):
                found, emitted, work = trial(n, low, high, budget)
                direct = [r for r in range(low, high + 1, 4)
                          if split_cost(n - 1, r) <= budget]
                assert direct == emitted
                assert found == (expected if needed <= budget else None)
                totals.update(work)
                # If the budget exhausted, apply the matched Fermat baseline
                # while skipping its already-tested candidates. The smaller
                # test order is public; confirm with a complete direct walk.
                if found is None:
                    failed = set(emitted)
                    used = work['candidate_isqrts']
                    for r in range(low, high + 1, 4):
                        if r not in failed:
                            used += 1
                            if square(n, r) is not None:
                                break
                    assert used == len(emitted) + midpoint_tests - bisect_right(emitted, factor_sum)
                else:
                    used = work['candidate_isqrts']
                totals['cached_fermat_completion_isqrts'] += used
                totals['completion_beats_fermat'] += used < midpoint_tests
                totals['completion_ties_fermat'] += used == midpoint_tests
                totals['completion_loses_to_fermat'] += used > midpoint_tests
                if found is not None:
                    totals['fermat_isqrts_on_hit_products'] += midpoint_tests
                if found and budget == needed and budget > 0:
                    rows.append((midpoint_tests - work['candidate_isqrts'], n,
                                 needed, midpoint_tests, work['candidate_isqrts'],
                                 work['dp_states'], work['dp_edges'], p, q))
    # Pick the largest observed root-count saving among new unit-split
    # witnesses for which neither ordinary nor signed canonical partitions
    # give any square, even if both groups may vary. Record the selection.
    for row in sorted(rows, reverse=True):
        controls = canonical_checks(row[1])
        if all(squares == 0 for _, squares in controls.values()):
            return dict(sorted(hist.items())), baseline, budget_runs, row, controls
    raise AssertionError('expected a new small split witness')


def full_width():
    root = Path(__file__).resolve().parents[1]
    fixtures = [('signed-trinomial-products', 'signed-trinomial-second-2048', 0),
                ('equal-six-budget', 'six-budget-displaced-2048', 2)]
    with TemporaryDirectory() as folder:
        for filename, case, max_budget in fixtures:
            rows = json.loads((root / 'benchmarks' / (filename + '.json')).read_text())
            row = next(item for item in rows if item['id'] == case)
            n = int(row['n'])
            low, high = interval(n)
            work = Counter(window_isqrts=2)
            prior = set()
            found = None
            menus = []
            for k in range(max_budget + 1):
                table = BorrowTable(n - 1, low, high, k)
                menus.append(table.total)
                for r in table.candidates():
                    if r in prior:
                        continue
                    prior.add(r)
                    work['candidate_isqrts'] += 1
                    found = square(n, r)
                    if found:
                        break
                work.update(table.work)
                if found:
                    break
            assert found and list(map(str, sorted(found))) == sorted(row['factors'], key=int)
            assert split_cost(n - 1, r) == k == max_budget
            assert n.bit_length() == 2048 and all(p.bit_length() == 1024 for p in found)
            source = Path(folder) / (case + '.lean')
            source.write_text(render_certificate(n, sorted(found)))
            verify_file(source)
            matched = (r - low)//4 + 1
            expected = ([1], 1, 684) if max_budget == 0 else ([0, 0, 256], 256, 1018)
            assert (menus, work['candidate_isqrts'], matched.bit_length()) == expected
            print(case, 'budgets tested', menus, 'work', dict(work),
                  'matched Fermat count bit length', matched.bit_length())


if __name__ == '__main__':
    direct_controls()
    costs, baseline, runs, example, controls = census()
    assert baseline['candidate_isqrts'] == 9247
    assert [row['hit_products'] for row in runs] == [152, 314, 591]
    assert [row['cached_fermat_completion_isqrts'] for row in runs] == [10126, 10729, 11833]
    print('Minimum splits on all products:', costs)
    print('Matched Fermat:', dict(baseline))
    for k, run in enumerate(runs):
        print('Budget', k, dict(run))
    print('Selected example (saving, N, budget, Fermat roots, DP candidate roots, '
          'DP states, DP edges, p, q):', example, controls)
    _, n, budget, _, _, _, _, p, q = example
    r = p + q - 2
    low, high = interval(n)
    print('Control residual, companion, split coin exponents, public candidates:',
          r, n - 1 - r, split_witness(n - 1, r), trial(n, low, high, budget)[1])
    full_width()
