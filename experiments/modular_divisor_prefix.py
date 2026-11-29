"""Recover a toy factor sum using adjacent divisor prefixes observed modulo an odd modulus."""

import argparse
import json
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path

from experiments import divisor_alias_interval as fourier
from experiments import divisor_grid_census as grid
from experiments.periodic_wheel_controls import divisor_sums


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'modular-divisor-prefix.json'


def prefix_mod(d, m):
    """Fold off-diagonal pairs (a,b),(b,a) into one modular row through floor(d/a)."""
    if d < 0 or m <= 0 or m % 2 == 0:
        raise ValueError('The degree must be nonnegative and the modulus positive and odd')
    acc = rows = max_acc = max_update = max_product = 0
    for a in range(2, isqrt(d) + 1):
        t = d//a - a
        # The diagonal contributes a. Above it, b=a+j contributes 2a+j for j=1..t.
        left, right = (t//2, t+1) if t % 2 == 0 else (t, (t+1)//2)
        cross = ((2*a) % m) * (t % m)
        triangle = (left % m) * (right % m)
        update = acc + a % m + cross % m + triangle % m
        acc = update % m
        rows += 1
        max_acc = max(max_acc, acc)
        max_update = max(max_update, update)
        max_product = max(max_product, cross, triangle)
    work = dict(rows=rows, row_quotients=rows, modular_products=2*rows,
                accumulator_updates=rows, modulus_reductions=8*rows,
                largest_reduced_accumulator_bits=max_acc.bit_length(),
                largest_unreduced_update_bits=max_update.bit_length(),
                largest_modular_product_bits=max_product.bit_length())
    return acc, work


def sum_band(n, factor_bits):
    """Public upper endpoint from 5s < 10(floor(sqrt(N))+1) + 2^(b-1)."""
    h = isqrt(n)
    return 2*h, (10*(h+1) + 2**(factor_bits-1) - 1)//5


def lift_sum(n, m, before, at, factor_bits):
    if m <= 0 or m % 2 == 0:
        raise ValueError('Expected a positive odd modulus')
    lo, hi = sum_band(n, factor_bits)
    if hi-lo >= 4*m:
        raise ValueError('The public sum band must have width less than 4m')
    residue = (at-before) % m
    offset_four = (n+1-lo) % 4
    multiplier = ((residue-lo-offset_four) * pow(4, -1, m)) % m
    offset = offset_four + 4*multiplier
    if lo+offset > hi:
        raise ValueError('The supplied residues miss the public sum band')
    return lo+offset


def residue_count(lo, hi, residue, modulus):
    first = lo + (residue-lo) % modulus
    return max(0, 1 + (hi-first)//modulus)


def recover(n, bits, m):
    before, lower_work = prefix_mod(n-1, m)
    at, upper_work = prefix_mod(n, m)
    candidate = lift_sum(n, m, before, at, bits)
    factors = fourier.split_from_sum(n, candidate)
    if factors is None:
        raise ArithmeticError('The recovered sum failed the exact square and product checks')
    lo, hi = sum_band(n, bits)
    residue = (at-before) % m
    even = residue if residue % 2 == 0 else residue+m
    trial, remainders = grid.direct_factor(n, bits)
    if factors != trial:
        raise ArithmeticError('The modular result and balanced trial returned different factors')
    costs = {key: (max(lower_work[key], upper_work[key]) if key.startswith('largest_')
                   else lower_work[key]+upper_work[key]) for key in lower_work}
    return dict(n=str(n), modulus=m, band=[lo, hi], prefix_residues=[before, at],
                subtraction_wrap=at < before, sum_residue=residue, s_mod_four=(n+1)%4,
                candidates_mod_m=residue_count(lo, hi, residue, m),
                even_candidates_mod_m=residue_count(lo, hi, even, 2*m),
                lifted_sum=candidate, factors=[str(x) for x in factors],
                rows_per_prefix=[lower_work['rows'], upper_work['rows']],
                modular_prefix_work=costs, balanced_trial_remainders=remainders)


def check_oracle(rows):
    """Independently build the exact ordinary divisor-sum prefixes after all modular reads."""
    wanted = {int(row['n']) for row in rows}
    maximum = max(wanted)
    sums = divisor_sums(maximum)
    exact = {}
    current = 0
    for d in range(2, maximum+1):
        previous = current
        current += sums[d] - d - 1
        if d in wanted:
            exact[d] = (previous, current)
    for row in rows:
        prefixes = exact[int(row['n'])]
        if list(x % row['modulus'] for x in prefixes) != row['prefix_residues']:
            raise AssertionError('Independent divisor-sum prefix disagrees with the folded modular prefix')
    return exact, dict(maximum_degree=maximum, prefix_additions=maximum-1,
                       divisor_sieve_additions=sum(maximum//i for i in range(1, maximum+1)))


def study():
    primes = [p for p in range(128, 256)
              if all(p % k for k in range(2, isqrt(p)+1))]
    expected = {p*q: [str(p), str(q)] for p, q in combinations(primes, 2) if (p*q).bit_length() == 16}
    # The recovery gets only the product, the common bit width and the fixed observation modulus.
    rows = [recover(n, 8, 2**3-1) for n in sorted(expected)]
    worked = recover(323, 5, 15)
    exact, oracle_cost = check_oracle([worked, *rows])
    if any(row['factors'] != expected[int(row['n'])] for row in rows) or worked['factors'] != ['17','19']:
        raise AssertionError('Recovered factors differ from the census labels')
    first_wrap = next(row for row in rows if row['subtraction_wrap'] and row['even_candidates_mod_m'] > 1)
    totals = Counter()
    maxima = Counter()
    for row in rows:
        for key, value in row['modular_prefix_work'].items():
            if key.startswith('largest_'):
                maxima[key] = max(maxima[key], value)
            else:
                totals[key] += value
    maxima['largest_full_prefix_bits_in_oracle'] = max(exact[int(row['n'])][1].bit_length() for row in rows)
    return dict(
        observable='Two independent residues of exact unit-root divisor prefixes modulo m. The checked '
                   'integer readings are obtained by modular computation; bounded real samples do not '
                   'supply them. A folded row performs one division by its coordinate, two modular '
                   'products and one accumulator update. Modulus reduction counts exclude parity and '
                   'halving, the final CRT calculation, and the independent verification.',
        selection='All full-width products of two distinct eight-bit primes, sorted by product, use '
                  'm=7. The second worked example is the first subtraction wrap with at least two '
                  'even sums compatible with m alone. The 323 control uses m=15.',
        census=dict(products=len(rows), recovered=len(rows), modulus=7,
                    subtraction_wraps=sum(row['subtraction_wrap'] for row in rows),
                    multiple_even_lifts_mod_m=sum(row['even_candidates_mod_m']>1 for row in rows),
                    wraps_with_multiple_even_lifts=sum(row['subtraction_wrap'] and
                                                      row['even_candidates_mod_m']>1 for row in rows),
                    total_modular_prefix_work=dict(totals), maxima=dict(maxima),
                    total_balanced_trial_remainders=sum(row['balanced_trial_remainders'] for row in rows)),
        controls=[dict(row, ordinary_prefixes=list(exact[int(row['n'])])) for row in (worked, first_wrap)],
        independent_oracle_work=oracle_cost,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Modular divisor prefix receipt differs from replay')
        print('Verified the complete eight-bit product census and the modular prefix controls.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
