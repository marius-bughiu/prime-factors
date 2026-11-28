"""How often can the high and low bits of N predict a short interval containing q/p?"""

import argparse
import hashlib
import json
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import NamedTuple

from experiments.local_midpoint_lanes import is_prime


FIXTURE = Path(__file__).resolve().parents[1]/'benchmarks/quotient-strip-ratio-advice.json'


class Sample(NamedTuple):
    n: int
    p: int
    q: int
    root: int
    dyadic_bin: int
    held: bool

    def ratio(self):
        return Fraction(self.q, self.p)

    def center_endpoint(self, upper):
        sign = 1 if upper else -1
        return Fraction(2*self.root*self.q+sign*self.p, 2*self.root*self.p)


def cohort(bits, denominator):
    width = 2*bits
    primes = [p for p in range(1<<(bits-1), 1<<bits) if is_prime(p)]
    cubes = [k**3 for k in range(1<<((width+2)//3))]
    rows = []
    for p, q in combinations(primes, 2):
        n = p*q
        if n.bit_length() != width:
            continue
        r = bisect_right(cubes, n)-1
        digest = hashlib.sha256(f'ratio-word-v1:{n}'.encode('ascii')).digest()
        held = int.from_bytes(digest[:4], 'big')%5 == 0
        rows.append(Sample(n, p, q, r, (q-p)*denominator//p, held))
    rows.sort(key=Sample.ratio)
    # At equal coordinates, all left endpoints come before any right endpoints.
    points = sorted((row.center_endpoint(upper), upper, row) for row in rows for upper in (False, True))
    return rows, [(upper, row) for _, upper, row in points]


def sliding_window(rows, denominator):
    """Maximize a closed, freely positioned interval of width 1/denominator."""
    left = 0
    best = 0
    start = None
    for right, row in enumerate(rows):
        while (row.q*rows[left].p-rows[left].q*row.p)*denominator > row.p*rows[left].p:
            left += 1
        if right-left+1 > best:
            best = right-left+1
            start = rows[left]
    return best, start


def key(n, width, high, low):
    return ((n>>(width-high))<<low) | (n&((1<<low)-1))


def exact_check(rows, denominator, fixed, natural, start, center):
    """Independent enumeration of all candidate left endpoints on the 8-bit cohorts."""
    ratios = [row.ratio() for row in rows]
    length = Fraction(1, denominator)
    candidates = [(sum(left <= x <= left+length for x in ratios), left) for left in ratios]
    max_fixed = max(count for count, _ in candidates)
    expected_fixed = min(left for count, left in candidates if count == max_fixed)
    intervals = [(row.center_endpoint(False), row.center_endpoint(True)) for row in rows]
    ends = [left for left, _ in intervals]
    overlaps = [(sum(left <= c <= right for left, right in intervals), c) for c in ends]
    max_natural = max(count for count, _ in overlaps)
    expected_natural = min(c for count, c in overlaps if count == max_natural)
    if ((fixed, start.ratio()) != (max_fixed, expected_fixed)
            or (natural, center.center_endpoint(False)) != (max_natural, expected_natural)):
        raise ArithmeticError('Sliding window or interval-overlap tie rule disagrees with enumeration')


def fit(rows, events, width, high, low, denominator, *, keep_rules):
    """The fitting inputs decide which labels the encoder can see."""
    cells = defaultdict(list)
    for row in rows:
        cells[key(row.n, width, high, low)].append(row)
    active = defaultdict(int)
    best = {}
    for upper, row in events:
        cell = key(row.n, width, high, low)
        active[cell] += -1 if upper else 1
        if not upper and active[cell] > best.get(cell, (0, None))[0]:
            best[cell] = (active[cell], row)
    if any(active.values()):
        raise ArithmeticError('Unclosed intervals in natural-width fit')
    counts = Counter(occupied_cells=len(cells))
    rules = {}
    for cell, members in cells.items():
        bin_counts = Counter(row.dyadic_bin for row in members)
        aligned = max(bin_counts.values())
        winning_bin = min(j for j, c in bin_counts.items() if c == aligned)
        fixed, start = sliding_window(members, denominator)
        natural, center = best[cell]
        if fixed < aligned:
            raise ArithmeticError('Gridded interval exceeds the optimal freely positioned interval')
        if width == 16:
            exact_check(members, denominator, fixed, natural, start, center)
        counts['singleton_cells'] += len(members)==1
        counts['largest_cell'] = max(counts['largest_cell'], len(members))
        counts.update(oracle_dyadic=aligned, oracle_fixed=fixed, oracle_natural=natural)
        if keep_rules:
            rules[cell] = (winning_bin, start, center)
    return counts, rules


def score(held, rules, fallback, width, high, low, denominator):
    """Pick the interval from the word alone, then reveal the held-out ratio for scoring."""
    result = Counter()
    for row in held:
        cell = key(row.n, width, high, low)
        winning_bin, left, center = rules.get(cell, fallback)
        result['held_seen_cell'] += cell in rules
        difference = row.q*left.p-left.q*row.p
        fixed = 0 <= difference and denominator*difference <= row.p*left.p
        # center is q₀/p₀−1/(2r₀), the smallest optimal training interval endpoint.
        numerator = 2*center.root*center.q-center.p
        denom = 2*center.root*center.p
        natural = 2*row.root*abs(row.q*denom-row.p*numerator) <= row.p*denom
        result.update(held_dyadic=int(row.dyadic_bin==winning_bin), held_fixed=int(fixed),
                      held_natural=int(natural))
    return result


def study(bits):
    width = 2*bits
    denominator = 1<<(width//3)
    rows, events = cohort(bits, denominator)
    # Restriction preserves the exact order of the training ratios and endpoints.
    train = [row for row in rows if not row.held]
    train_events = [(upper, row) for upper, row in events if not row.held]
    held = [row for row in rows if row.held]
    sizes = ((0, 0), (4, 0), (0, 4), (8, 0), (0, 8), (4, 4), (8, 4), (4, 8), (8, 8),
             (12, 8), (8, 12), (12, 12), (width-5, 4), (width, 0))
    results = {}
    fallback = None
    for high, low in sizes:
        if high+low > width:
            continue
        oracle, _ = fit(rows, events, width, high, low, denominator, keep_rules=False)
        _, rules = fit(train, train_events, width, high, low, denominator, keep_rules=True)
        if high == low == 0:
            fallback = rules[0]
        measures = score(held, rules, fallback, width, high, low, denominator)
        results[f'{high}+{low}'] = dict(oracle, **measures)
    complete = results[f'{width}+0']
    if complete['singleton_cells'] != len(rows) or complete['held_seen_cell']:
        raise ArithmeticError('Full product fingerprint failed its uniqueness control')
    return dict(prime_bits=bits, product_bits=width, products=len(rows), training=len(train),
                held=len(held), fixed_width_denominator=denominator,
                cube_root_range=[min(r.root for r in rows), max(r.root for r in rows)],
                word_bits_high_plus_low=results)


DESCRIPTION = dict(
    population=('Every unordered pair of distinct b-bit primes whose product has 2b bits, each counted once. '
                'A feature consists of the indicated leading and trailing product bits, including the '
                'fixed leading and trailing ones.'),
    precision=('For D=2^floor(2b/3), oracle_dyadic and oracle_fixed optimize intervals of identical '
               'width 1/D. The first uses half-open bins starting at 1+j/D, choosing the smallest '
               'winning j. The second chooses a closed interval starting at a sample ratio, taking the '
               'smallest tied starting ratio. For r=floor(cuberoot N), oracle_natural chooses one '
               'center per cell, scoring |q/p−center|≤1/(2r). It takes the smallest center maximizing '
               'the number of overlapping closed intervals.'),
    split=('Fold zero is held out, with fold=int.from_bytes(SHA256(ASCII("ratio-word-v1:"+decimal(N)))'
           '[:4],"big") modulo 5. Each held_* hit count uses only training labels to fit its rules. '
           'A word unseen in training uses the same method fitted to the entire training population. '
           'The oracle_* columns use labels from all products in that census.'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true', help='also enumerate all 14-bit prime pairs')
    args = parser.parse_args()
    expected = json.loads(FIXTURE.read_text())
    if DESCRIPTION != expected['definitions']:
        raise SystemExit('Ratio advice census definitions differ from the fixture')
    for bits in ((8, 10, 12, 14) if args.extended else (8, 10, 12)):
        if study(bits) != expected['cohorts'][str(bits)]:
            raise SystemExit(f'{bits}-bit ratio advice census differs from the fixture')
    print('Verified full-width product word fits and held-out predictions through '
          + ('14-bit' if args.extended else '12-bit')+' prime factors.')
