"""Certify the first sufficient cutoff at three fixed widths divisible by three."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path

from experiments.ninth_prefix_query_counts import minimum_menu
from experiments.regulator_trace_controls import jacobi

FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/three-dyadic-prefix-menus.json'
MENUS = {96: (2, 3, 6, 9), 192: (4, 6, 12, 18), 384: (4, 8, 15, 17, 20, 24, 35)}
PRIME_CONTROLS = {96: ((17, 97), (11, 19)), 192: ((79, 191), (11, 307)),
                  384: ((79, 383), (11, 307))}


def signed_sum(p, q):
    total = p + q
    return (total if total % 8 == 2 else -total) % 32


def floor_word(p, q, width, last):
    return sum(((j*(p*q)//width + j*p//width + j*q//width) % 2) << (j-1)
               for j in range(1, last+1))


def direct_control(p, q, width, last):
    if not (p < q and all(t > 1 and all(t % d for d in range(2, isqrt(t)+1)) for t in (p, q))):
        raise ValueError('control needs two distinct ordered primes')
    n = p*q
    cutoffs = [j*n//width for j in range(1, last+1)]
    # Accumulate inclusive signed Jacobi sums, including coincident cutoffs if present.
    wanted = set(cutoffs)
    totals = {0: 0}
    total = 0
    for x in range(1, cutoffs[-1]+1):
        total += jacobi(x, n)
        if x in wanted:
            totals[x] = total
    signed = [totals[stop] for stop in cutoffs]
    word = sum((v % 2) << i for i, v in enumerate(signed))
    if word != floor_word(p, q, width, last):
        raise ArithmeticError('direct character parity disagrees with the floor profile')
    return dict(n=str(n), factors=[str(p), str(q)], product_remainder=n % width,
                signed_sum=signed_sum(p, q), raw_word=word, last_signed_reading=signed[-1],
                positions=cutoffs[-1])


def census(width):
    menu = MENUS[width]
    last = max(menu)
    selected = sum(1 << (j-1) for j in menu)
    differences = set()
    count = attained = 0
    panels = []
    for n in range(1, width, 8):
        if n % 3 == 0:
            continue
        panels.append(n)
        states = defaultdict(set)
        for p in range(1, width, 2):
            if gcd(p, width) != 1:
                continue
            q = n*pow(p, -1, width) % width
            if p > q:
                continue
            count += 1
            word = floor_word(p, q, width, last)
            states[word].add(signed_sum(p, q))
        if any(len(answers) != 1 for answers in states.values()):
            raise ArithmeticError('full prefix through proposed cutoff is ambiguous')
        attained += len(states)
        for (w, s), (v, t) in combinations(states.items(), 2):
            if s != t:
                differences.add(w ^ v)
    if not all(d & selected for d in differences):
        raise ArithmeticError('selected menu misses a pair of different answers')
    first = max((d & -d).bit_length() for d in differences)
    controls = [direct_control(*pair, width, last) for pair in PRIME_CONTROLS[width]]
    x, y = controls
    if not (first == last and x['raw_word'] ^ y['raw_word'] == 1 << (last-1)
            and x['product_remainder'] == y['product_remainder'] and x['signed_sum'] != y['signed_sum']):
        raise ArithmeticError('the claimed optimal cutoff lacks its prime witnesses')
    row = dict(width=width, public_product_modulus=width, product_remainders=len(panels),
               unordered_factor_residue_pairs=count, attained_panel_prefix_words=attained,
               first_sufficient_numerator=first, sufficient_numerators=list(menu), prime_controls=controls)
    if width in (96, 192):
        row['minimum_readings_at_this_cutoff'] = len(minimum_menu(differences))
    return row


def study():
    return [census(width) for width in MENUS]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = study()
    if args.check:
        if data != json.loads(FIXTURE.read_text()):
            raise SystemExit('mixed-grid prime prefix census changed')
        print('Verified three fixed widths and six directly measured prime products.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
