"""Census of signed sum bytes for product classes modulo 768 and readings at width 384."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from experiments.ninth_prefix_query_counts import minimum_menu
from experiments.three_dyadic_prefix_menus import MENUS, direct_control, floor_word

FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/three-dyadic-signed-byte.json'
BASE = MENUS[384]
EXTRA = (3, 6, 30)
COMPOSED = tuple(sorted(BASE + EXTRA))
EIGHT = (4, 8, 17, 20, 23, 24, 29, 35)
PRIME_CONTROLS = {
    3: ((23, 863), (239, 263)),
    6: ((11, 83), (227, 251)),
    30: ((103, 239), (23, 1471)),
    35: ((79, 383), (11, 307)),
}


def select(sites):
    return sum(1 << (j-1) for j in sites)


def signed_byte(p, q):
    s = p+q
    return (s if s % 8 == 2 else -s) % 256


def rows():
    """One row per unordered pair of unit residues; equal residues remain eligible."""
    for n in range(1, 768, 8):
        if n % 3 == 0:
            continue
        group = []
        for p in range(1, 768, 2):
            if p % 3 == 0:
                continue
            q = n*pow(p, -1, 768) % 768
            if p <= q:
                group.append((floor_word(p, q, 384, 35), signed_byte(p, q)))
        yield n, group


def controls():
    result = []
    for j, pair in PRIME_CONTROLS.items():
        items = []
        for p, q in pair:
            data = direct_control(p, q, 384, 35)
            items.append(dict(n=data['n'], factors=data['factors'], panel=p*q % 768,
                              sum_byte=signed_byte(p, q), raw_word=data['raw_word']))
        a, b = items
        changed = a['raw_word'] ^ b['raw_word']
        mask = (1 << 35)-1 if j == 35 else select(COMPOSED)
        if not (a['panel'] == b['panel'] and a['sum_byte'] != b['sum_byte']
                and changed & mask == 1 << (j-1)):
            raise ArithmeticError('the prime control does not isolate its numerator')
        result.append(dict(numerator=j, matched_sites='all through 35' if j == 35 else 'composed ten', products=items))
    return result


def study():
    cases = list(rows())
    differences = set()
    for _, group in cases:
        observations = sorted(set(group))
        differences.update(w ^ v for (w, s), (v, t) in combinations(observations, 2) if s != t)
    if 0 in differences:
        raise ArithmeticError('the full scanned grid fails on a fixed public class')
    missing = {d for d in differences if not d & select(BASE)}
    fixed = []
    for size in range(4):
        for additions in combinations(EXTRA, size):
            mask = select(BASE + additions)
            count = 0
            for _, group in cases:
                options = defaultdict(set)
                for w, s in group:
                    options[w & mask].add(s)
                count += sum(len(options[w & mask]) > 1 for w, _ in group)
            fixed.append(dict(added=list(additions), ambiguous_unordered_pairs=count))
    replacements = tuple(j for j in range(1, 36) if j not in BASE)
    pairs = [pair for pair in combinations(replacements, 2) if all(d & select(pair) for d in missing)]
    singles = [j for j in replacements if all(d & select((j,)) for d in missing)]
    if (5, 6) not in pairs:
        raise ArithmeticError('the proposed two-site addition does not distinguish every byte')
    optimum = minimum_menu(differences)
    if not all(d & select(EIGHT) for d in differences) or len(optimum) != len(EIGHT):
        raise ArithmeticError('the published eight-site list disagrees with the minimum fixed menu')
    irredundant = []
    for size in range(len(COMPOSED)+1):
        for js in combinations(COMPOSED, size):
            mask = select(js)
            if all(d & mask for d in differences):
                irredundant.append(list(js))
        if irredundant:
            break
    return dict(width=384, public_product_modulus=768, eligible_product_panels=len(cases),
                unordered_factor_residue_pairs=sum(len(g) for _, g in cases),
                full_grid_distinguishing_masks=len(differences), minimum_fixed_readings=len(optimum),
                verified_eight_site_menu=list(EIGHT), original_menu=list(BASE), proposed_additions=fixed,
                shortest_subsets_of_composed=irredundant, single_additions_to_original=singles,
                sufficient_two_site_additions_to_original=len(pairs), example_two_site_addition=[5, 6],
                prime_controls=controls())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = study()
    if args.check:
        if data != json.loads(FIXTURE.read_text()):
            raise SystemExit('mixed-grid signed-byte census changed')
        print('Verified 8,320 residue pairs, the eight-site minimum and four matched prime controls.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
