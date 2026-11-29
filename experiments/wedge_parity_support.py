"""Check the first two bits of strict disk-wedge counts using one and two split primes."""

import argparse
import json
from bisect import bisect_right
from collections import Counter
from itertools import accumulate
from math import isqrt
from pathlib import Path

from experiments.gap_coverage import primes_through


CENSUS_LIMIT = 4096
LARGE_CONTROL = 65536
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'wedge-parity-support.json'


def prime_table(limit):
    """Build the split-prime list and the exact dense table π₁(y) for 0 ≤ y ≤ limit."""
    primes = primes_through(limit)
    split = [p for p in primes if p % 4 == 1]
    indicators = [0] * (limit+1)
    for p in split:
        indicators[p] = 1
    counts = list(accumulate(indicators))
    work = dict(sieve_flag_entries=limit+1, sieve_mark_writes=sum(
        (limit-p*p)//p + 1 for p in primes if p*p <= limit),
        sieve_candidate_flags_read=max(0, isqrt(limit)-1),
        sieve_output_flags_read=max(0, limit-1), primes_tested_mod_four=len(primes),
        split_primes=len(split), table_indicator_entries=limit+1,
        table_indicator_updates=len(split), table_entries=len(counts), table_prefix_additions=limit)
    return split, counts, work


def geometric_prefixes(limit):
    """Enumerate actual integer pairs 0 < x < y by their squared norms."""
    shell = [0] * (limit+1)
    rows = isqrt(limit//2)
    for x in range(1, rows+1):
        for y in range(x+1, isqrt(limit-x*x)+1):
            shell[x*x+y*y] += 1
    return list(accumulate(shell)), dict(row_square_roots=rows, visited_wedge_points=sum(shell))


def support_prefixes(limit, split):
    """Enumerate representations a*p^j*k², retaining multiplicity at shared degrees."""
    first, higher = [0] * (limit+1), [0] * (limit+1)
    for a in (1, 2):
        for p in split:
            if a*p > limit:
                break
            weight = a*p
            dest = first
            while weight <= limit:
                for k in range(1, isqrt(limit//weight)+1):
                    dest[weight*k*k] += 1
                weight *= p
                dest = higher
    return list(accumulate(first)), list(accumulate(higher))


def grouped_first_power(d, pi_one, modulus=None):
    """Group equal floor(d/(a*k²)); combine their coefficients before modular reads."""
    weights = Counter()
    groups = 0
    ungrouped_terms = 0
    for a in (1, 2):
        top = d//a
        k = 1
        while 5*k*k <= top:  # The first prime congruent to 1 mod 4 is 5.
            y = top//(k*k)
            end = isqrt(top//y)
            weights[y] += end-k+1
            ungrouped_terms += end-k+1
            groups += 1
            k = end+1

    total = queries = 0
    for y, count in weights.items():
        coefficient = count if modulus is None else count % modulus
        if not coefficient:
            continue
        total += coefficient * pi_one[y]
        queries += 1
    return (total if modulus is None else total % modulus), dict(
        ungrouped_terms=ungrouped_terms, quotient_groups=groups,
        group_endpoint_square_roots=groups, variable_integer_quotients=2*groups,
        distinct_arguments=len(weights), prime_count_table_reads=queries)


def higher_powers(d, split):
    """For j≥2 only split primes p≤sqrt(d/a) occur."""
    mass = terms = prime_visits = 0
    for a in (1, 2):
        top = d//a
        count = bisect_right(split, isqrt(top))
        prime_visits += count
        for i in range(count):
            p = split[i]
            power = p*p
            while power <= top:
                mass += isqrt(top//power)
                terms += 1
                power *= p
    return mass, dict(prime_range_square_roots=2, split_prime_range_searches=2,
                      split_prime_visits=prime_visits, prime_power_terms=terms,
                      term_square_roots=terms, term_quotients=terms)


def two_prime_bases(limit, split):
    """All p^i q^j ≤ limit with p<q split primes and i,j positive."""
    bases = []
    work = Counter()
    for index, p in enumerate(split):
        if p*p >= limit:
            break
        work['smaller_primes_visited'] += 1
        for j in range(index+1, len(split)):
            q = split[j]
            work['prime_pair_product_tests'] += 1
            if p*q > limit:
                break
            work['qualifying_prime_pairs'] += 1
            first = p
            while first*q <= limit:
                second = first*q
                while second <= limit:
                    bases.append(second)
                    second *= q
                first *= p
    work['prime_power_products'] = len(bases)
    return sorted(bases), dict(work)


def two_prime_mass(d, bases):
    """Sum the two square-root contributions for prime-power products up to d."""
    total = terms = 0
    for base in bases:
        if base > d:
            break
        quotient = d//base
        total += isqrt(quotient) + isqrt(quotient//2)
        terms += 1
    return total, dict(variable_quotients=terms, halvings=terms, term_square_roots=2*terms)


def two_prime_prefixes(limit, bases):
    shell = [0] * (limit+1)
    for base in bases:
        for weight in (base, 2*base):
            for k in range(1, isqrt(limit//weight)+1):
                shell[weight*k*k] += 1
    return list(accumulate(shell))


def adjacent_semiprimes(limit, wedge, first, higher, pairs):
    """Factor labels check the observed jump only after the prefix values are built."""
    primes = primes_through(limit//3)
    grows = flat = 0
    for i, p in enumerate(primes):
        if p == 2:
            continue
        if p*p >= limit:
            break
        for q in primes[i+1:]:
            n = p*q
            if n > limit:
                break
            if n % 4 != 1:
                continue
            change = pairs[n]-pairs[n-1]
            if (first[n]+higher[n] != first[n-1]+higher[n-1]
                    or wedge[n]-wedge[n-1] != 2*change or change not in (0, 1)
                    or ((p+q-n-1) % 8 == 0) != (change == 1)):
                raise AssertionError(f'Adjacent two-prime term differs at {n}')
            grows += change
            flat += 1-change
    return dict(distinct_odd_products_one_mod_four=grows+flat,
                two_prime_shell_one_and_sum_equals_product_plus_one_mod_eight=grows,
                two_prime_shell_zero_and_other_sum_mod_eight=flat)


def control(d, split, pi_one):
    rows = isqrt(d//2)
    wedge = sum(isqrt(d-x*x)-x for x in range(1, rows+1))
    exact, full_work = grouped_first_power(d, pi_one)
    first_parity, parity_work = grouped_first_power(d, pi_one, 2)
    first_mod_four, mod_four_work = grouped_first_power(d, pi_one, 4)
    tail, tail_work = higher_powers(d, split)
    bases, base_work = two_prime_bases(d, split)
    pairs, pair_work = two_prime_mass(d, bases)
    if (first_mod_four+tail+2*pairs) % 4 != wedge % 4:
        raise AssertionError(f'Grouped mod-four reading differs at cutoff {d}')
    if (first_parity+tail) % 2 != wedge % 2 or exact % 2 != first_parity:
        raise AssertionError(f'Grouped reading differs at cutoff {d}')
    return dict(cutoff=d, wedge_count=wedge, direct_wedge_row_square_roots=rows,
                first_power_mass=exact, higher_power_mass=tail, total_support_mass=exact+tail,
                common_parity=wedge % 2, full_first_power_reads=full_work['prime_count_table_reads'],
                first_power_parity_work=parity_work, higher_power_work=tail_work,
                two_prime_mass=pairs, corrected_mass=exact+tail+2*pairs, common_mod_four=wedge % 4,
                first_power_mod_four_table_reads=mod_four_work['prime_count_table_reads'],
                two_prime_setup=base_work, two_prime_evaluation=pair_work)


def study():
    split, pi_one, table_work = prime_table(CENSUS_LIMIT)
    geometric, geometry_work = geometric_prefixes(CENSUS_LIMIT)
    first, higher = support_prefixes(CENSUS_LIMIT, split)
    differ = []
    flips = []
    bases, base_work = two_prime_bases(CENSUS_LIMIT, split)
    pairs = two_prime_prefixes(CENSUS_LIMIT, bases)
    previous_gap = previous_corrected_gap = 0
    excess_shells = corrected_excess_shells = 0
    missing_correction = []
    missing_integer_mass = []
    for d, wedge in enumerate(geometric):
        support = first[d]+higher[d]
        full_first, _ = grouped_first_power(d, pi_one)
        bit, _ = grouped_first_power(d, pi_one, 2)
        tail, _ = higher_powers(d, split)
        if full_first != first[d] or bit != first[d] % 2 or tail != higher[d] or support % 2 != wedge % 2:
            raise AssertionError(f'Independent formula or multiplicity mismatch at {d}')
        if support != wedge:
            differ.append(d)
        if (wedge-first[d]) % 2:
            flips.append(d)
        pair_mass, _ = two_prime_mass(d, bases)
        first_mod_four, _ = grouped_first_power(d, pi_one, 4)
        corrected_gap = wedge-support-2*pair_mass
        if (pair_mass != pairs[d] or first_mod_four != first[d] % 4
                or corrected_gap % 4 or corrected_gap < previous_corrected_gap):
            raise AssertionError(f'Two-prime shell correction differs at {d}')
        if (wedge-support) % 4:
            missing_correction.append(d)
        if corrected_gap:
            missing_integer_mass.append(d)
        corrected_excess_shells += int(corrected_gap > previous_corrected_gap)
        previous_corrected_gap = corrected_gap
        gap = wedge-support
        if gap < previous_gap:
            raise AssertionError(f'Support exceeds wedge multiplicity on shell {d}')
        excess_shells += int(gap > previous_gap)
        previous_gap = gap

    large_split, large_table, large_work = prime_table(LARGE_CONTROL)
    return dict(census=dict(cutoffs=CENSUS_LIMIT+1, maximum=CENSUS_LIMIT,
                            matching_parities=CENSUS_LIMIT+1, unequal_integer_counts=len(differ),
                            first_unequal_integer_count=differ[0], first_power_wrong_parities=len(flips),
                            first_cutoff_requiring_higher_powers=flips[0],
                            maximum_absolute_integer_difference=previous_gap,
                            shells_with_excess_wedge_multiplicity=excess_shells,
                            prime_table_setup=table_work, geometric_setup=geometry_work,
                            enumerated_first_power_representations=first[-1],
                            enumerated_higher_power_representations=higher[-1]),
                controls=[dict(cutoff=d, wedge_count=geometric[d], first_power_mass=first[d],
                               higher_power_mass=higher[d], total_support_mass=first[d]+higher[d])
                          for d in (24, 25, 64, 65, 125)],
                second_order=dict(matching_mod_four=CENSUS_LIMIT+1,
                                  first_cutoff_requiring_two_prime_correction=missing_correction[0],
                                  wrong_residues_without_two_prime_correction=len(missing_correction),
                                  first_unequal_corrected_integer_count=missing_integer_mass[0],
                                  unequal_corrected_integer_counts=len(missing_integer_mass),
                                  shells_with_positive_corrected_surplus=corrected_excess_shells,
                                  maximum_corrected_surplus=previous_corrected_gap,
                                  two_prime_setup=base_work, enumerated_two_prime_representations=pairs[-1],
                                  adjacent_semiprimes=adjacent_semiprimes(CENSUS_LIMIT, geometric, first, higher, pairs),
                                  boundary_controls=[dict(cutoff=n, wedge=geometric[n-1:n+1],
                                                         one_prime=[first[x]+higher[x] for x in (n-1, n)],
                                                         two_prime=pairs[n-1:n+1])
                                                     for n in (65, 437, 493, 1105)]),
                larger_control=dict(prime_table_setup=large_work,
                                    measurement=control(LARGE_CONTROL, large_split, large_table)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if json.loads(RECEIPT.read_text()) != result:
            raise SystemExit('Wedge-parity receipt differs from replay')
        print(f"Verified wedge residues modulo four at {result['census']['cutoffs']} consecutive cutoffs and at {LARGE_CONTROL}.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
