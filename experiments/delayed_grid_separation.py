"""Earliest distinguishing cutoffs on finite fixed-denominator raw grids."""

import argparse
import json
from math import gcd
from pathlib import Path

from experiments.positive_grid_affine_rank import raw_word
from experiments.regulator_trace_controls import jacobi


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'delayed-grid-separation.json'
WIDTHS = (8, 16, 32, 64, 128, 256, 512, 1024)
MEASURED = ((1, 17, 113), (2, 31, 223), (3, 47, 79), (4, 193, 449))


def site_menus(width):
    numerators = range(1, width//2)
    return dict(positive=[b for b in numerators if b % 8 in (1, 7)],
                negative=[b for b in numerators if b % 8 in (3, 5)],
                odd=[b for b in numerators if b % 2], all=list(numerators))


def cumulative_masks(sites):
    masks = []
    mask = 0
    for b in sites:
        mask |= 1 << (b-1)
        masks.append(mask)
    return masks


def earliest_index(words, masks):
    """The prefix equivalence classes only split as more sites become available."""
    low, high = 0, len(masks)
    while low < high:
        mid = (low+high)//2
        if len({w & masks[mid] for w in words}) == len(words):
            high = mid
        else:
            low = mid+1
    if low == len(masks):
        raise ArithmeticError('the entire menu failed to separate the supplied states')
    return low


def collision(pairs, words, previous_mask):
    seen = {}
    for pair, word in zip(pairs, words):
        prior = word & previous_mask
        if prior in seen:
            return [list(seen[prior]), list(pair)]
        seen[prior] = pair
    raise ArithmeticError('the preceding cutoff already separated the states')


def census(width):
    size = width//8
    menus = site_menus(width)
    masks = {name: cumulative_masks(bs) for name, bs in menus.items()}
    bounds = {name: dict(earliest_panel_min=width, earliest_panel_max=0) for name in menus}
    for panel in range(1, width, 8):
        pairs = []
        for a in range(1, width, 4):
            c = panel*pow(a, -1, width) % width
            if a <= c:
                pairs.append((a, c))
        if len(pairs) != size+1:
            raise ArithmeticError('incorrect oriented state count')
        words = [raw_word(a, c, width, menus['all']) for a, c in pairs]
        for name, bs in menus.items():
            j = earliest_index(words, masks[name])
            first = bs[j]
            totals = bounds[name]
            totals['earliest_panel_min'] = min(totals['earliest_panel_min'], first)
            if first > totals['earliest_panel_max']:
                previous = masks[name][j-1] if j else 0
                totals.update(earliest_panel_max=first, example_public_panel=panel,
                              earlier_collision=collision(pairs, words, previous))
    return dict(width=width, public_panels=size, states_per_panel=size+1,
                modeled_raw_cells=size*(size+1)*(width//2-1), menus=bounds)


def predicted(size, slope, b):
    residue = slope*b % 8
    return int(b < min(residue, 8-residue)*size)


def direct_control(slope, p, q):
    width = 128
    n = p*q
    signed = coprimes = previous = word = 0
    for b in range(1, width//2):
        endpoint = b*n//width
        for x in range(previous+1, endpoint+1):
            signed += jacobi(x, n)
            coprimes += gcd(x, n) == 1
        raw = signed % 2
        if raw != coprimes % 2 or raw != predicted(width//8, slope, b):
            raise ArithmeticError('direct prefix parity differs from the predicted slope threshold')
        word |= raw << (b-1)
        previous = endpoint
    return word, dict(slope=slope, n=n, prime_factors=[str(p), str(q)],
                      public_remainder=n % width, raw_word_hex=hex(word),
                      max_shared_direct_positions=previous)


def study():
    words, controls = {}, []
    for slope, p, q in MEASURED:
        words[slope], row = direct_control(slope, p, q)
        controls.append(row)
    menus = site_menus(128)
    pairs = []
    for a, c, name, expected in ((3, 4, 'positive', 49), (3, 4, 'negative', 19),
                                  (3, 4, 'odd', 19), (1, 4, 'negative', 51),
                                  (2, 4, 'odd', 33), (1, 3, 'all', 17), (3, 4, 'all', 2)):
        different = [b for b in menus[name] if (words[a] ^ words[c]) >> (b-1) & 1]
        if different[0] != expected:
            raise ArithmeticError('first disagreement on an actual prime pair changed')
        pairs.append(dict(slopes=[a, c], menu=name, first_site=different[0],
                          disagreeing_sites=len(different)))
    return dict(census=[census(width) for width in WIDTHS], measured_width=128,
                products=controls, measured_first_differences=pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = study()
    if args.check:
        if data != json.loads(RECEIPT.read_text()):
            raise SystemExit('delayed-grid-separation receipt differs')
        print('Verified every public panel through width 1024 and every numerator on four genuine products.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
