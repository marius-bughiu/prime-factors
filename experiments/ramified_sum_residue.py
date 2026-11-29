"""Compare measured and product-only factor-sum residues on a bounded semiprime census."""

import argparse
import json
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

from experiments.affine_radix_holdout import draw_prime
from experiments.divisor_alias_interval import split_from_sum
from experiments.divisor_grid_census import direct_factor
from experiments.gap_coverage import primes_through
from experiments.grouped_reciprocal_prefix import direct, grouped
from experiments.modular_divisor_prefix import lift_sum
from experiments.reciprocal_fermat_holdout import bounds


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'ramified-sum-residue.json'
BITS = 11
MODULUS = 15


def decode(n, m, s):
    """Lift an observed sum modulo a positive odd squarefree m coprime to n."""
    disc = s*s - 4*n
    gain = gcd(m, disc)
    if gain == 1:
        return gain, s % m
    slope = 2*s*(m//gain)
    digit = -(disc//gain) * pow(slope, -1, gain) % gain
    return gain, (s + m*digit) % (m*gain)


def unit_support_table(m):
    """Independent exhaustive support for every unit product modulo m²."""
    square = m*m
    units = [(x, pow(x, -1, square)) for x in range(square) if gcd(x, square) == 1]
    table = {r: {(x + (r*inv % square)) % square for x, inv in units} for r, _ in units}
    cost = dict(modulus_squared=square, gcd_tests=square, inversions=len(units),
                product_residues=len(table), ordered_unit_pairs=len(units)**2)
    return table, cost


def read_prefixes(n, m):
    """Compute both cutoffs independently without factors or the observed difference."""
    values = []
    reductions = 0
    row_quotients = 0
    for cutoff in (n-1, n):
        work = {}
        values.append(direct(cutoff, m, storage=work))
        row_quotients += max(0, isqrt(cutoff)-1)
        reductions += work['scalar_modulus_reductions']
    return values, dict(prefix_evaluations=2, prefix_square_roots=2,
                        row_quotients=row_quotients, row_products=row_quotients,
                        modulus_reductions=reductions)


def candidate_sets(n, bits, m, readings, support):
    """Build sums from the public product, the pair of residues and the promised factor width."""
    low, high = bounds(n, bits)
    s = (readings[1] - readings[0]) % m
    gain, lifted = decode(n, m, s)
    square = m*m
    observed_support = {t for t in support if t % m == s}
    if observed_support != set(range(lifted, square, m*gain)):
        raise AssertionError('Decoded residue differs from exhaustive support modulo m²')

    four = list(range(low + (n+1-low) % 4, high+1, 4))
    elementary = [t for t in four if (n % 4 != 3 or t % 8 == (n+1) % 8)
                  and (n % 3 != 2 or t % 3 == 0)]
    stages = dict(public_mod4=four, public_elementary=elementary,
                  public_oracle=[t for t in elementary if t % square in support],
                  observed_mod4=[t for t in four if t % m == s],
                  lifted_mod4=[t for t in four if t % (m*gain) == lifted],
                  observed_elementary=[t for t in elementary if t % m == s],
                  lifted_elementary=[t for t in elementary if t % (m*gain) == lifted])
    return (low, high), s, gain, lifted, stages


def stopping_point(n, sums):
    """Count each square test, including the confirming test on a singleton list."""
    for rank, candidate in enumerate(sums, 1):
        pair = split_from_sum(n, candidate)
        if pair is not None:
            return pair, rank
    raise AssertionError('The search did not recover a valid pair')


def study(bits=BITS, m=MODULUS):
    if bits < 4 or bits > BITS or m <= 1 or m % 2 == 0 or m > 35:
        raise ValueError('Expected factor width 4..11 and odd squarefree modulus 3..35')
    if any(m % (p*p) == 0 for p in range(2, isqrt(m)+1)):
        raise ValueError('The decoder requires a squarefree modulus')
    primes = [p for p in primes_through((1 << bits)-1) if p.bit_length() == bits]
    labels = {p*q: (p, q) for p, q in combinations(primes, 2)
              if (p*q).bit_length() == 2*bits and gcd(p*q, m) == 1}
    oracle, setup = unit_support_table(m)
    totals = {}
    work = Counter()
    gains = Counter()
    comparisons = Counter()
    controls = {}
    for n in sorted(labels):
        readings, prefix_work = read_prefixes(n, m)
        work.update(prefix_work)
        support = oracle[n % (m*m)]
        band, residue, gain, lifted, stages = candidate_sets(n, bits, m, readings, support)
        work['oracle_band_membership_tests'] += len(stages['public_elementary'])
        work['oracle_support_entries_filtered_for_complete_ring_check'] += len(support)
        work['decoded_residues_enumerated_for_complete_ring_check'] += m//gain
        gains[str(gain)] += 1
        work['decoder_discriminant_gcds'] += 1
        if gain > 1:
            work['decoder_modular_inversions'] += 1
        counts = {}
        ranks = {}
        for name, sums in stages.items():
            pair, rank = stopping_point(n, sums)
            if pair != labels[n]:
                raise AssertionError('Recovery disagrees with the census label')
            counts[name] = len(sums)
            ranks[name] = rank
            stage = totals.setdefault(name, Counter())
            stage['candidates'] += len(sums)
            stage['singleton_before_square'] += len(sums) == 1
            stage['ambiguous_before_square'] += len(sums) > 1
            stage['square_tests_to_split'] += rank
            stage['needed_multiple_square_tests'] += rank > 1
            stage['max_candidates'] = max(stage['max_candidates'], len(sums))
        trial, remainders = direct_factor(n, bits)
        if trial != labels[n]:
            raise AssertionError('Balanced trial disagrees with the census label')
        work['balanced_odd_trial_remainders'] += remainders
        comparisons.update(dict(
            product_2_mod3=n % 3 == 2, product_3_mod4=n % 4 == 3,
            both_free_conditions=n % 3 == 2 and n % 4 == 3,
            trial_used_fewer_remainders_than_prefix_quotients=remainders < prefix_work['row_quotients'],
            lift_pruned_after_elementary=counts['lifted_elementary'] < counts['observed_elementary'],
            lift_new_singleton_after_elementary=counts['lifted_elementary'] == 1 < counts['observed_elementary'],
            lift_saved_square_tests_after_elementary=ranks['lifted_elementary'] < ranks['observed_elementary'],
            reading_pruned_product_oracle=counts['lifted_elementary'] < counts['public_oracle'],
            reading_new_singleton_over_product_oracle=counts['lifted_elementary'] == 1 < counts['public_oracle'],
        ))
        examples = dict(
            lift_resolves=counts['lifted_elementary'] == 1 < counts['observed_elementary']
                          and counts['public_oracle'] > 1,
            no_gain_late_split=gain == 1 and ranks['lifted_elementary'] > 1,
            product_oracle_resolves=counts['public_oracle'] == 1 < counts['public_elementary'],
        )
        for tag, qualifies in examples.items():
            if qualifies and tag not in controls:
                controls[tag] = dict(n=str(n), factors=list(map(str, trial)), band=list(band),
                                     prefix_readings=readings, observed=residue, gain=gain, lifted=lifted,
                                     stage_candidate_counts=counts, stage_square_tests_to_split=ranks,
                                     measured_lift_survivors=stages['lifted_elementary'],
                                     prefix_row_quotients=prefix_work['row_quotients'],
                                     balanced_trial_remainders=remainders)
    return dict(
        population=dict(factor_bits=bits, product_bits=2*bits, primes_in_band=len(primes),
                        products=len(labels), observation_modulus=m),
        selection='Every full-width product of two distinct primes of the stated width, coprime to '
                  'the fixed modulus. Labels generate the census and verify recovered pairs only. '
                  'Each control is the least product meeting its named condition.',
        search='All stages use the same inclusive band. With U=2^bits−1 and '
               'a=max(2^(bits−1),ceil(N/U)), the endpoints are ceil(sqrt(4N)) and a+floor(N/a). '
               'The scans test ascending sums and include the confirming discriminant test and exact '
               'product check. A singleton has a determined sum before this confirmation.',
        stages='Mod4 starts with S=N+1 mod4. Elementary also uses S=N+1 mod8 when N=3 mod4 '
               'and S=0 mod3 when N=2 mod3. Public oracle additionally admits only sums x+N/x mod m² '
               'for units x modulo m². Observed uses just the measured sum residue modulo m. '
               'Lifted uses the decoded residue modulo m*g. Each observed and lifted stage uses '
               'the public filter named in its suffix.',
        observation_work='Both modular proper-divisor prefixes are computed independently from their '
                         'cutoffs, with one quotient, multiplication and accumulation per x=2..floor(sqrt(D)), '
                         'plus one square root, a closed correction and final halving per prefix. '
                         'The scalar evaluator reduces each batch of up to 4096 rows and the final '
                         'corrected sum modulo 2m. Accounting for the census, bounds, decoding, oracle '
                         'and post-read verification is separate from these row counts. Odd trial '
                         'starts at the public balanced lower factor bound and stops at the first divisor.',
        oracle_check='For every input, conditioning the complete product-only support modulo m² on '
                     'the measured residue modulo m must give exactly the decoded progression over '
                     'the full ring. This finite comparison uses no primality or true factor residue.',
        local_oracle_setup=setup, complete_ring_checks=len(labels),
        gain_histogram={k: gains[k] for k in sorted(gains, key=int)},
        totals={name: dict(counts) for name, counts in totals.items()}, comparisons=dict(comparisons),
        work=dict(work), controls=controls, adaptive_ternary_controls=adaptive_controls())


def adaptive_modulus(n):
    """Specialize modulusAt(9,N) to the four public unit classes."""
    if gcd(n, 6) != 1:
        raise ValueError('The adaptive controls require a product coprime to six')
    if n % 4 == 3:
        return 255 if n % 3 == 1 else 253
    return 507 if n % 3 == 1 else 511


def adaptive_search(n, readings):
    """Replay the bounded 16-bit specialization of the Lean candidate scan."""
    m = adaptive_modulus(n)
    h = isqrt(n)
    anchor = 2*h
    stride = 8 if n % 4 == 3 else 4
    offset = (readings[1] - readings[0] - anchor) % m
    candidates = [anchor + offset + k*m for k in range(3*stride)]
    dyadic = [s for s in candidates if (s-n-1) % stride == 0]
    if n % 3 == 1:
        accepted = [s for s in dyadic if (s % 3 == 2 and (s-n-1) % 9 == 0)
                    or (s % 3 == 1 and (s+n+1) % 9 == 0)]
    else:
        accepted = [s for s in dyadic if s % 3 == 0]
    if len(accepted) != 1:
        raise ValueError('The supplied readings did not select exactly one gated sum')
    result = accepted[0]
    upper = (128*(h+1) + 11*(1 << 15) - 1)//64
    if result > upper:
        raise ValueError('The accepted sum exceeds the public 16-bit width bound')
    return dict(modulus=m, capacity_bits=(m-1).bit_length(), sum=result, band=[anchor, upper],
                candidates=len(candidates), candidates_after_dyadic=len(dyadic),
                candidates_after_ternary=len(accepted), gate_tests_to_first=candidates.index(result)+1)


def adaptive_controls():
    seed = b'adaptive-ternary-sum-v1'
    rows = {}
    for sample in range(256):
        pair = tuple(sorted(draw_prime(side, sample, bits=16, seed=seed) for side in (b'p', b'q')))
        n = pair[0]*pair[1]
        key = (n % 4, n % 3)
        if pair[0] == pair[1] or n.bit_length() != 32 or key in rows:
            continue
        m = adaptive_modulus(n)
        readings, scalar_work = read_prefixes(n, m)
        result = adaptive_search(n, readings)
        if split_from_sum(n, result['sum']) != pair:
            raise AssertionError('Adaptive readings failed the discriminant and product check')

        grouped_cost = Counter()
        for d, scalar in zip((n-1, n), readings):
            value, cost = grouped(d, m)
            if value != scalar:
                raise AssertionError('Grouped prefix disagrees with the optimized scalar reading')
            grouped_cost.update(cost)

        old_modulus = (1 << 11)-1
        old_readings, old_work = read_prefixes(n, old_modulus)
        old_sum = lift_sum(n, old_modulus, *old_readings, 16)
        if old_sum != result['sum'] or old_work != scalar_work:
            raise AssertionError('The 11-bit baseline differs in recovered sum or scalar operation counts')
        trial, remainders = direct_factor(n, 16)
        if trial != pair:
            raise AssertionError('Independent balanced trial returned another pair')
        rows[key] = dict(sample=sample, product_mod4=key[0], product_mod3=key[1], n=str(n),
                         factors=list(map(str, pair)), adaptive_readings=readings, **result,
                         baseline_readings=old_readings, scalar_work_per_modulus=scalar_work,
                         grouped_updates=grouped_cost['accumulator_updates'],
                         grouped_variable_quotients_and_divmods=grouped_cost['variable_quotients_and_divmods'],
                         grouped_small_fixed_quotients=grouped_cost['small_fixed_quotients'],
                         balanced_trial_remainders=remainders)
        if len(rows) == 4:
            break
    if len(rows) != 4:
        raise AssertionError('The bounded deterministic sample missed a public residue class')
    return dict(factor_bits=16, product_bits=32, modulus_scale=9, baseline_modulus=2047,
                selection='For sample indices starting at zero, draw the two SHAKE-256 primes with '
                          'draw_prime, 16 bits, seed adaptive-ternary-sum-v1 and side labels p,q. '
                          'Keep the first distinct full-width pair in each (N mod4,N mod3) class.',
                method='Starting at twice the integer square root plus the measured offset, scan 12 '
                       'or 24 candidates spaced by the adaptive modulus, as in decodeUsing. All '
                       'candidates are checked here to verify uniqueness. Gate tests to first gives '
                       'the stopping cost. The band is reported independently. The scalar evaluator '
                       'computes both adaptive readings and both 11-bit baseline readings. The same '
                       'scalar operation counts apply to each pair of readings. Grouped counts are '
                       'an independent replay of the adaptive readings; integer operation costs differ.',
                rows=[rows[key] for key in sorted(rows)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Ramified sum residue receipt differs from replay')
        print(f"Verified {result['population']['products']} products, exact local supports and four adaptive controls.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
