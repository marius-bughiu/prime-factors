"""Count punctured two-square shells on fixed progressions of small prime products."""

import argparse
import json
from array import array
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path

from experiments.gap_coverage import primes_through


# (residue, modulus, maximum absolute offset)
WINDOWS = ((185, 288, 3), (3289, 3528, 2), (13241, 14112, 6))
WIDTHS = (9, 10)
CONTROLS = ((769, 1009), (643, 883))
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'isolated-shell-readings.json'


def shell_sieve(limit):
    """Count each unordered 0≤a≤b once, retaining axis and diagonal points."""
    strict = array('I', [0]) * (limit + 1)
    edge = bytearray(limit + 1)
    visits = 0
    last = isqrt(limit // 2)
    for a in range(last + 1):
        aa = a*a
        top = isqrt(limit - aa)
        for b in range(a, top + 1):
            n = aa + b*b
            if a == 0 or a == b:
                edge[n] += 1
            else:
                strict[n] += 1
        visits += top - a + 1
    return strict, edge, dict(cutoff=limit, cells_per_table=limit+1,
                              table_payload_bytes=(strict.itemsize+1)*(limit+1),
                              row_bound_square_roots=last+2, coordinate_pair_writes=visits)


def prime_answers(p):
    """Determine both local square answers by testing one member of each ± root pair."""
    minus_one = plus_two = False
    for r in range((p+1)//2):
        y = r*r % p
        minus_one |= y == p-1
        plus_two |= y == 2
    return minus_one, plus_two


def reading(p, q, strict, edge, local):
    n = p*q
    first = local[p][0] and local[q][0]
    second = local[p][1] and local[q][1]
    factor_class = {(True, True): 1, (True, False): 5, (False, True): 7, (False, False): 3}[first, second]
    expected_sum = ((n+1) if first else -(n+1)) % 16
    if not (n%8 == 1 and p%8 == q%8 == factor_class and (p+q)%16 == expected_sum
            and edge[n] == 0 and strict[n] == 2*int(first)):
        raise ArithmeticError(f'Coordinate, square-residue or factor-sum check failed at {n}')
    return first, second


def neighbor_counts(n, radius, strict, edge):
    sites = (j for j in range(n-radius, n+radius+1) if j != n)
    occupied = points = 0
    for j in sites:
        count = strict[j] + edge[j]
        occupied += count > 0
        points += count
    return occupied, points


def window_census(bits, spec, full, strict, edge, local):
    residue, modulus, radius = spec
    low, high = 1 << (2*bits-1), (1 << (2*bits))-1
    centers = range(low+(residue-low)%modulus, high+1, modulus)
    all_occupied = sum(neighbor_counts(n, radius, strict, edge)[0] for n in centers)
    answers = Counter()
    sums = Counter()
    jumps = Counter()
    occupied = points = pairs = 0
    for p, q in full:
        n = p*q
        if n % modulus != residue:
            continue
        first, second = reading(p, q, strict, edge, local)
        answers[first, second] += 1
        jumps[strict[n]] += 1
        sums[(p+q)%8] += 1
        pairs += 1
        hits, total = neighbor_counts(n, radius, strict, edge)
        occupied += hits
        points += total
    if all_occupied:
        raise ArithmeticError(f'Found a represented neighbor in the {residue} modulo {modulus} progression')
    return dict(residue=residue, modulus=modulus, radius=radius,
                integer_centers=len(centers), integer_neighbor_sites=2*radius*len(centers),
                integer_nonempty_neighbor_shells=all_occupied,
                prime_products=pairs, product_neighbor_sites=2*radius*pairs,
                product_nonempty_neighbor_shells=occupied, product_neighbor_representations=points,
                center_jump_zero=jumps[0], center_jump_two=jumps[2],
                factor_sum_mod8={'2': sums[2], '6': sums[6]},
                minus_one_and_plus_two={key: answers[flags] for key, flags in (
                    ('yes_yes', (True, True)), ('yes_no', (True, False)),
                    ('no_yes', (False, True)), ('no_no', (False, False)))})


def control(p, q, strict, edge, local):
    n = p*q
    first, second = reading(p, q, strict, edge, local)
    coords = []
    for a in range(1, isqrt(n//2)+1):
        b = isqrt(n-a*a)
        if a < b and a*a+b*b == n:
            coords.append([a, b])
    if len(coords) != strict[n] or n%3528 != 3289:
        raise ArithmeticError('Matched control differs from the shell sieve or public progression')
    return dict(product=str(n), expected_prime_factors=[str(p), str(q)], factor_sum=p+q,
                sum_mod8=(p+q)%8, sum_mod16=(p+q)%16, minus_one_square=first,
                plus_two_square=second, strict_coordinates=coords,
                nonnegative_shell_counts=[strict[j]+edge[j] for j in range(n-2,n+3)],
                direct_center_square_roots=1+isqrt(n//2))


def study():
    largest = (1 << max(WIDTHS))-1
    primes = primes_through(largest)
    local = {p: prime_answers(p) for p in primes if p >= 1 << (min(WIDTHS)-1)}
    strict, edge, cost = shell_sieve((1 << (2*max(WIDTHS))) - 1 + max(r for _, _, r in WINDOWS))
    cost.update(prime_sieve_limit=largest, prime_sieve_flag_bytes=largest+1,
                prime_sieve_mark_writes=sum((largest-p*p)//p+1 for p in primes if p*p<=largest),
                local_prime_tables=len(local), local_modular_squares=sum((p+1)//2 for p in local))
    rows = []
    for bits in WIDTHS:
        band = [p for p in local if p.bit_length() == bits]
        full = [(p, q) for p, q in combinations(band, 2) if (p*q).bit_length() == 2*bits]
        rows.append(dict(prime_bits=bits, product_bits=2*bits, primes=len(band),
                         pairs_before_width_filter=len(band)*(len(band)-1)//2,
                         full_width_products=len(full), products_one_mod8=sum(p*q%8 == 1 for p, q in full),
                         product_class_tests=len(full)*len(WINDOWS),
                         progressions=[window_census(bits, spec, full, strict, edge, local)
                                       for spec in WINDOWS]))
    return dict(selection='All sorted pairs of distinct primes of each fixed width with a full-width '
                          'product. Each progression is counted separately. Matched controls use the '
                          'two chosen products in IsolatedTwoSquareShells.control_products.',
                measurement='A shared coordinate sieve measures the center jump at 0<a<b and all '
                            'neighboring representations at 0≤a≤b, including axes and the diagonal. '
                            'Each neighbor site is counted once per window. The independent answer '
                            'oracle tests squares modulo each labeled prime and combines answers '
                            'by CRT. Factor labels validate the answers and sum modulo 16.',
                cost=cost, census=rows, controls=[control(p, q, strict, edge, local) for p, q in CONTROLS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('The isolated shell receipt differs')
        print('Verified isolated shell windows, both square answers and prime sums.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
