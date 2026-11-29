"""Exact sampling costs for opposite prime-sum classes at the fixed mod-512 toy grid."""

import argparse
import json
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path

from experiments.projective_word_moments import jacobi


NUMERATORS = tuple(range(1, 32, 2))
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'raw-prefix-sum-sampling.json'
# These pairs were selected to collide at every numerator below the panel cutoff.
COLLISIONS = (((17, 241), (31, 479)), ((7, 367), (23, 223)), ((13, 149), (23, 151)),
              ((13, 61), (17, 137)), ((13, 293), (29, 149)), ((17, 89), (97, 137)),
              ((5, 61), (19, 43)), ((31, 167), (73, 113)))


def unsigned(s):
    return min(s % 512, -s % 512)


def panel(public):
    """Give all residues of the first odd factor modulo 512 the full public partner."""
    outcomes = {}
    signs = {}
    for a in range(1, 512, 2):
        b = public*pow(a, -1, 512) % 512
        word = sum(((j*public//64 + j*a//64 + j*b//64) % 2) << i
                   for i, j in enumerate(NUMERATORS))
        signs.setdefault(word, set()).add((a+b) % 512)
        answer = unsigned(a+b)
        if outcomes.setdefault(word, answer) != answer:
            raise ArithmeticError('the full odd sampling grid failed to determine the sum class')
    if any(len(values) != 2 or sum(values) != 512 for values in signs.values()):
        raise ArithmeticError('a complete raw word distinguished the two opposite residues')
    return outcomes


def differences(outcomes):
    return {x ^ y for x, y in combinations(outcomes, 2) if outcomes[x] != outcomes[y]}


def winning_menu(gaps):
    """Enumerate combinations in increasing size, then choose the earliest endpoint."""
    for size in range(1, 17):
        winning = []
        for indices in combinations(range(16), size):
            mask = sum(1 << i for i in indices)
            if all(mask & d for d in gaps):
                winning.append(indices)
        if winning:
            indices = min(winning, key=lambda row: (row[-1], row))
            return [NUMERATORS[i] for i in indices], len(winning)
    raise ArithmeticError('full menu failed')


def earliest_cutoff(gaps):
    return next(NUMERATORS[i] for i in range(16) if all((2**(i+1)-1) & d for d in gaps))


def three_query_cutoff(outcomes, increasing=False):
    """A finite decision tree search; both descendants must succeed after each test."""
    @lru_cache(maxsize=None)
    def fits(words, depth, first, stop):
        if len({outcomes[w] for w in words}) <= 1:
            return True
        if depth == 0:
            return False
        for i in range(first, stop):
            left = tuple(w for w in words if not (w >> i) & 1)
            right = tuple(w for w in words if (w >> i) & 1)
            if left and right:
                following = i+1 if increasing else 0
                if fits(left, depth-1, following, stop) and fits(right, depth-1, following, stop):
                    return True
        return False

    words = tuple(sorted(outcomes))
    return next((j for i, j in enumerate(NUMERATORS, 1) if fits(words, 3, 0, i)), None)


def prefix_readings(n, numerators):
    """Evaluate both direct counters independently on the same positions using only the product."""
    edges = [(j*n//64, j) for j in numerators]
    result = {}
    previous = signed = coprimes = 0
    for endpoint, j in edges:
        for x in range(previous+1, endpoint+1):
            signed += jacobi(x, n)
            coprimes += int(gcd(x, n) == 1)
        if signed % 2 != coprimes % 2:
            raise ArithmeticError('Jacobi prefix and coprime-count parity differ')
        result[j] = signed % 2
        previous = endpoint
    return result


def control(pair, last):
    records = []
    for p, q in pair:
        n = p*q
        readings = prefix_readings(n, range(1, last+1, 2))
        # Factors enter only after both direct product-based readings.
        oracle = {j: (j*n//64+j*p//64+j*q//64) % 2 for j in readings}
        if oracle != readings:
            raise ArithmeticError('direct prefix parity differs from the residue table')
        records.append(dict(n=n, prime_factors=[str(p), str(q)], public_mod512=n % 512,
                            sum_class=unsigned(p+q), bits=[readings[j] for j in readings],
                            symbol_or_gcd_scan_positions=last*n//64))
    one, two = records
    if not (one['public_mod512'] == two['public_mod512'] and one['sum_class'] != two['sum_class']
            and one['bits'][:-1] == two['bits'][:-1] and one['bits'][-1] != two['bits'][-1]):
        raise ArithmeticError('earliest numerator witness failed')
    return records


def replay():
    classes = []
    all_gaps = set()
    for index, public in enumerate(range(1, 64, 8)):
        outcomes = panel(public)
        gaps = differences(outcomes)
        if len(outcomes) != 9 or len(set(outcomes.values())) != 7:
            raise ArithmeticError('wrong raw word or outcome count')
        for higher in range(public+64, 512, 64):
            other = panel(higher)
            if set(other) != set(outcomes) or differences(other) != gaps:
                raise ArithmeticError('upper public bits changed the sampling partitions')
            # Compare the complete equality relations, including coincident differences.
            if any((outcomes[a] == outcomes[b]) != (other[a] == other[b])
                   for a, b in combinations(outcomes, 2)):
                raise ArithmeticError('upper public bits changed which words identify the same sum')
        winning, how_many = winning_menu(gaps)
        cutoff = earliest_cutoff(gaps)
        if winning[-1] != cutoff:
            raise ArithmeticError('minimum cardinality and minimum endpoint failed to coexist')
        classes.append(dict(public_mod64=public, preselected=winning, earliest=cutoff,
                            minimum_size_menus=how_many, three_query_earliest=three_query_cutoff(outcomes),
                            increasing_three_query_earliest=three_query_cutoff(outcomes, increasing=True),
                            earlier_collision=control(COLLISIONS[index], cutoff)))
        all_gaps.update(gaps)
    fixed, count = winning_menu(all_gaps)
    return dict(denominator=64, odd_numerators=list(NUMERATORS), public_panels=64,
                first_factor_residues_per_panel=256, full_words_per_panel=9,
                sum_residues_per_full_word=2,
                unordered_sum_classes_per_panel=7, fixed_menu=fixed,
                minimum_size_fixed_menus=count, earliest_fixed_cutoff=earliest_cutoff(all_gaps),
                panels=classes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = replay()
    if args.check:
        if json.loads(RECEIPT.read_text()) != data:
            raise SystemExit('raw Jacobi prefix sampling receipt differs')
        print('All 64 panels and 16 independently measured toy products agree.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
