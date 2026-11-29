"""Bounded exact checks for the positive Newton grid at several dyadic widths."""

import argparse
import json
from collections import Counter, defaultdict
from math import comb
from pathlib import Path

from experiments.degree_seven_moment_replay import grid_exponent
from experiments.even_moment_pair_bounds import bernoulli_numbers, native_values
from experiments.regulator_trace_controls import jacobi


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'all-width-native-endings.json'
WIDTHS = (8, 16, 32, 64, 128, 256)
CONTROLS = ((3, 11, WIDTHS), (5, 13, WIDTHS), (7, 23, WIDTHS), (17, 41, WIDTHS),
            (17, 113, (32,)), (31, 127, (32,)), (11, 139, (128,)), (53, 181, (128,)))


def sample_indices(n, width):
    """Order the positive-square numerator lanes by their divided-square index."""
    size = width//8
    sites = [None]*size
    for b in range(1, width//2, 2):
        if b % 8 in (1, 7):
            index = ((n*b)**2-1)//16 % size
            if sites[index] is not None:
                raise ArithmeticError('two square indices coincide')
            sites[index] = b
    if None in sites:
        raise ArithmeticError('incomplete square-index permutation')
    return sites


def pascal_word(bits):
    """Use the ordinary binomial coefficients before reducing modulo two."""
    size = len(bits)
    return sum((sum(comb(j, r)*bits[j] for j in range(r, size)) % 2) << r
               for r in range(size))


def subset_word(bits):
    """Independent transform: sum over binary supersets of each index."""
    acc = list(bits)
    step = 1
    while step < len(acc):
        for i in range(len(acc)):
            if not i & step:
                acc[i] ^= acc[i+step]
        step *= 2
    return sum(bit << i for i, bit in enumerate(acc))


def floor_bits(p, q, width, sites):
    return [(b*p*q//width + b*p//width + b*q//width) % 2 for b in sites]


def scan_bits(n, tame, width, sites):
    """Scan one shared prefix, returning the parities in divided-square order."""
    running = previous = 0
    readings = {}
    for b in sorted(sites):
        endpoint = b*n//width
        running += sum(tame[previous+1:endpoint+1])
        readings[b] = running % 2
        previous = endpoint
    return [readings[b] for b in sites], previous


def leading_word(sums, size):
    """Apply successive (shift − (1+16r)) operators to the supplied signed values."""
    precision = 3+grid_exponent(size-1)
    row = [s % (1 << precision) for s in sums[:size]]
    if len(row) != size:
        raise ValueError('too few native signed readings')
    word = 0
    for r in range(size):
        bit, remainder = divmod(row[0], 1 << (grid_exponent(r)+2))
        if remainder:
            raise ArithmeticError('native coefficient violates the grid divisibility')
        word |= (bit % 2) << r
        root = 1+16*r
        row = [following-root*current for current, following in zip(row, row[1:])]
    return word


def native_control(p, q, widths):
    n = p*q
    size = max(widths)//8
    orders = tuple(range(0, 2*size, 2))
    bernoulli = bernoulli_numbers(max(orders)+1)
    tame = [jacobi(t, n) for t in range(n)]
    four, work4 = native_values(n, 4, tame, orders, bernoulli)
    eight, work8 = native_values(n, 8, tame, orders, bernoulli)
    sums = [four[u]+eight[u] for u in orders]
    rows = []
    for width in widths:
        sites = sample_indices(n, width)
        size = len(sites)
        measured = leading_word(sums, size)
        raw, end = scan_bits(n, tame, width, sites)
        model = floor_bits(p % width, q % width, width, sites)
        oracle = pascal_word(raw)
        if raw != model or measured != oracle or measured != subset_word(model):
            raise ArithmeticError('Bernoulli reading, actual Jacobi prefix, and residue model disagree')
        precision = 3+grid_exponent(size-1)
        if precision != 5*size-2-(size.bit_length()-1):
            raise ArithmeticError('last uniform precision mismatch')
        rows.append(dict(width=width, sample_count=size, precision_bits=precision,
                         leading_word=measured, last_native_sum_mod_power_of_two=str(sums[size-1] % (1 << precision)),
                         direct_prefix_positions=end))
    return dict(n=n, prime_factors=[str(p), str(q)], native_sum_at_zero=sums[0],
                tame_symbol_table_entries=n, native_power_accumulation_multiplications=work4+work8,
                widths=rows)


def orbit(p, q, width):
    x, y = (-p) % width, (-q) % width
    return {(p, q), (q, p), (x, y), (y, x)}


def census(width):
    size = width//8
    full_classes = shortened_classes = ordered_count = diagonal_mergers = 0
    sizes = Counter()
    for public in range(1, width, 8):
        sites = sample_indices(public, width)
        classes = defaultdict(set)
        for p in range(1, width, 2):
            q = public * pow(p, -1, width) % width
            signature = subset_word(floor_bits(p, q, width, sites))
            classes[signature].add((p, q))
            ordered_count += 1
        for pairs in classes.values():
            p, q = min(pairs)
            if pairs != orbit(p, q, width):
                raise ArithmeticError('actual ending class differs from swapping and simultaneous negation')
            sizes[len(pairs)] += 1
        shortened = defaultdict(list)
        for word, pairs in classes.items():
            shortened[word % (1 << (size-1))].append(pairs)
        merged = [groups for groups in shortened.values() if len(groups) > 1]
        if len(merged) != 1 or any(p != q for groups in merged for pairs in groups for p, q in pairs):
            raise ArithmeticError('removing the last degree must merge exactly two diagonal orbits per panel')
        diagonal_mergers += len(merged)
        full_classes += len(classes)
        shortened_classes += len(shortened)
    return dict(width=width, public_panels=size, ordered_residue_pairs=ordered_count,
                distinct_full_classes=full_classes, distinct_classes_without_last_bit=shortened_classes,
                diagonal_orbit_mergers_without_last_bit=diagonal_mergers,
                diagonal_two_member_orbits=sizes[2], off_diagonal_four_member_orbits=sizes[4])


def study():
    controls = [native_control(p, q, widths) for p, q, widths in CONTROLS]
    by_n = {c['n']: c for c in controls}
    matched = []
    for width, n1, n2 in ((32, 3937, 1921), (128, 1529, 9593)):
        readings = [by_n[n]['widths'][0]['leading_word'] for n in (n1, n2)]
        if n1 % width != n2 % width or readings[0] ^ readings[1] != 1 << (width//8-1):
            raise ArithmeticError('the last bit must be the only distinguishing projected bit')
        matched.append(dict(width=width, n=[n1, n2], common_product_residue=n1 % width, leading_words=readings,
                            zero_order_native_sums=[by_n[n]['native_sum_at_zero'] for n in (n1, n2)]))
    return dict(census=[census(width) for width in WIDTHS], native_controls=controls, last_degree_pairs=matched)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = study()
    if args.check:
        if data != json.loads(RECEIPT.read_text()):
            raise SystemExit('all-width native endings receipt differs')
        print('Checked 6 residue moduli and 8 products by independent native and raw calculations.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
