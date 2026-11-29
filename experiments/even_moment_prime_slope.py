"""Test the first changing digit on exact finite Bernoulli readings at small products."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

from experiments.even_moment_pair_bounds import bernoulli_numbers, native_values, valuation
from experiments.regulator_trace_controls import jacobi


MAX_INDEX = 32
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'even-moment-prime-slope.json'


def first_three_primes(residue):
    primes = []
    for n in range(residue, 74, 8):
        if n > 1 and all(n % d for d in range(2, isqrt(n)+1)):
            primes.append(n)
        if len(primes) == 3:
            return primes
    raise ArithmeticError('prime bound did not cover this class')


def exact_branches(n, last, bernoulli):
    """Compute the two native characters from N alone, before checking class predictions."""
    orders = range(0, 2*last+1, 2)
    tame = [jacobi(a, n) for a in range(n)]
    branches = []
    multiplications = 0
    for dyadic in (4, 8):
        row, work = native_values(n, dyadic, tame, orders, bernoulli)
        branches.append([row[order] for order in orders])
        multiplications += work
    return branches, multiplications


def normalize(readings):
    differences = [value-readings[0] for value in readings]
    if any(value % 16 for value in differences):
        raise ArithmeticError('the normalized readings are not integers')
    return [value // 16 for value in differences]


def evaluate(readings, active):
    normalized = normalize(readings)
    surplus = Counter()
    for a, t in combinations(range(len(readings)), 2):
        step = t-a
        s = valuation(step)
        delta = readings[t]-readings[a]
        precision = 1 << (s+5)
        if (delta-step*(readings[1]-readings[0])) % precision:
            raise ArithmeticError('linear slope congruence failed')
        if (delta-(int(active) << (s+4))) % precision:
            raise ArithmeticError('factor-class prediction failed')
        bits = valuation(delta)
        extra = 'zero difference' if bits is None else str(bits-s-4)
        surplus[extra] += 1
    image_sizes = []
    for k in range(1, 6):
        modulus = 1 << k
        block = [v % modulus for v in normalized[:modulus]]
        if any(normalized[t] % modulus != block[t % modulus] for t in range(len(readings))):
            raise ArithmeticError('residue depends on the index representative')
        if active:
            if len(set(block)) != modulus:
                raise ArithmeticError('a residue is missing from the permutation')
        elif any(v % 2 for v in block):
            raise ArithmeticError('expected every normalized residue to be even')
        image_sizes.append(len(set(block)))
    return dict(first_two=[str(v) for v in readings[:2]],
                excess_valuation_counts=dict(sorted(surplus.items())), image_sizes=image_sizes)


def replay():
    bernoulli = bernoulli_numbers(2*MAX_INDEX+1)
    census = [(p, q) for residue in (1, 3, 5, 7)
              for p, q in combinations(first_three_primes(residue), 2)]
    # This separate control already showed unequal neighboring valuations in the paired study.
    selected = (17, 193)
    rows = []
    selected_row = None
    example = None
    for p, q in [*census, selected]:
        n = p*q
        actual, work = exact_branches(n, MAX_INDEX, bernoulli)
        active = p % 8 in (3, 5)
        row = dict(n=n, primes=[p, q], common_residue=p%8, slope_bit=int(active),
                   native_odd_positions=6*n, unit_power_multiplications=work,
                   branches=[evaluate(values, active) for values in actual])
        if (p, q) == selected:
            pairs = [(0, 1), (1, 2), (0, 2), (16, 21)]
            row['eight_valuations'] = [[a, t, valuation(actual[1][t]-actual[1][a])] for a, t in pairs]
            selected_row = row
        else:
            rows.append(row)
        if n == 33:
            example = [[v % 16 for v in normalize(values)[:16]] for values in actual]
    return dict(maximum_half_order=MAX_INDEX, tested_residue_moduli=[2, 4, 8, 16, 32],
                branch_comparisons_per_product=MAX_INDEX*(MAX_INDEX+1), census=rows,
                separately_selected=selected_row, normalized_modulo_16_at_33=example)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    receipt = replay()
    if args.check:
        if json.loads(RECEIPT.read_text()) != receipt:
            raise SystemExit('even-moment prime-slope receipt differs')
        print('Verified all 12 prime-pair census rows, the selected surplus control and both normalized branches.')
    else:
        print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
