"""Count which low product classes each menu of ten supplied prefix parities resolves."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from experiments.regulator_trace_controls import jacobi

FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/joint-dyadic-sum-menus.json'
SITES = tuple((m, j) for m in (1, 3) for j in range(3, 8))
PANELS = range(1, 256, 8)


def oriented(p, q):
    s = p + q
    return (s if s % 8 == 2 else -s) % 256


def readings(p, q):
    """On a fixed panel, omitting known product digits preserves every collision."""
    return sum((((m*p) ^ (m*q)) >> j & 1) << i for i, (m, j) in enumerate(SITES))


def panel_states(n):
    for p in range(1, 256, 2):
        q = n * pow(p, -1, 256) % 256
        yield readings(p, q), oriented(p, q)


def differences(n):
    states = set(panel_states(n))
    return {a ^ b for (a, s), (b, t) in combinations(states, 2) if s != t}


def raw_word(n, normalized):
    public = sum(((m*n >> j) & 1) << i for i, (m, j) in enumerate(SITES))
    return normalized ^ public


def six_reading_counts():
    columns = (0, 2, 3, 4, 7, 8)
    counts = {}
    for n in PANELS:
        for signature, total in panel_states(n):
            word = raw_word(n, signature)
            observed = sum(((word >> col) & 1) << i for i, col in enumerate(columns))
            counts.setdefault((n, observed), Counter())[total] += 1
    ambiguous = [dict(panel=n, word=w, answers={str(s): count for s, count in sorted(c.items())})
                 for (n, w), c in sorted(counts.items()) if len(c) > 1]
    return dict(sites=[list(SITES[i]) for i in columns],
                observed_states=len(counts), ambiguous=ambiguous,
                ordered_residue_pairs=sum(sum(c.values()) for c in counts.values()),
                pairs_with_one_sum=sum(sum(c.values()) for c in counts.values() if len(c)==1))


def direct(p, q):
    n = p*q
    ends = [m*n // 2**j for m, j in SITES]
    totals = {stop: 0 for stop in ends}
    signed = 0
    for i in range(1, max(ends)+1):
        signed += jacobi(i, n)
        if i in totals:
            totals[i] = signed
    word = sum((totals[stop] % 2) << i for i, stop in enumerate(ends))
    if word != raw_word(n, readings(p, q)):
        raise ArithmeticError('a signed character parity differs from the low-residue model')
    return dict(n=n, factors=[str(p), str(q)], panel=n%256, signed_sum=oriented(p,q), raw_word=word)


def study():
    incompatible = {n: differences(n) for n in PANELS}
    # A mask works precisely if it hits a differing position for every pair
    # of distinct answers. A zero difference witnesses failure for every mask.
    panels = {
        mask: [n for n, diffs in incompatible.items() if all(mask & diff for diff in diffs)]
        for mask in range(1 << len(SITES))
    }
    def size(mask):
        return bin(mask).count('1')

    by_count = [max(len(ns) for mask, ns in panels.items() if size(mask) == k)
                for k in range(len(SITES)+1)]
    minimum = Counter(min((size(mask) for mask, ns in panels.items() if n in ns), default=None)
                      for n in PANELS)
    ordered_caps = sorted({Fraction(m, 2**j) for m, j in SITES})
    populations = {n: list(panel_states(n)) for n in PANELS}
    cutoffs = []
    for cap in ordered_caps:
        available = sum(1 << i for i, (m, j) in enumerate(SITES) if Fraction(m, 2**j) <= cap)
        best = len(panels[available])
        fewest = min(size(mask) for mask, ns in panels.items()
                     if mask & available == mask and len(ns) == best)
        single = 0
        for states in populations.values():
            answers = {}
            for word, total in states:
                answers.setdefault(word & available, set()).add(total)
            single += sum(len(answers[word & available]) == 1 for word, _ in states)
        cutoffs.append(dict(last_endpoint=str(cap), resolved_classes=best,
                            fewest_readings=fewest, ordered_pairs_with_one_sum=single))
    return dict(sites=[[m, j] for m, j in SITES], public_classes=len(PANELS),
                candidate_menus=len(panels), best_classes_by_menu_size=by_count, six_readings=six_reading_counts(),
                minimum_by_public_class={**{str(k): v for k, v in minimum.items() if k is not None},
                                         'unresolved': minimum[None]},
                unresolved_classes=sorted(set(PANELS)-set(panels[len(panels)-1])), cutoffs=cutoffs,
                direct_controls=[direct(p, q) for p, q in ((5,61),(19,43),(3,59),(13,53),(13,37),(11,67))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(FIXTURE.read_text()):
            raise SystemExit('joint dyadic menu census changed')
        print(f"Verified {result['candidate_menus']} menus on {result['public_classes']} product residues.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
