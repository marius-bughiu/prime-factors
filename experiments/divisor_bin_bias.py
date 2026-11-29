"""Fixed rules for exactly centered divisor bins, with post-selection checks on small products."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from statistics import median

from experiments.periodic_wheel_controls import SIGNED_BINS, divisor_sums


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'divisor-bin-bias.json'
PERIODS = (12, 13, 26)
CONTROLS = (77, 437, 3713)


def rules(n):
    """Select solely by the input residues, before looking at a sigma table or prime sum."""
    if n % 2 == 0 or n % 3 == 0 or n % 13 == 0:
        raise ValueError('The unit-bin comparison requires a product coprime to 78')
    return dict(opposite_13=((13, 4*n % 13, 1), (13, -4*n % 13, -1)),
                periods_13_26=((13, 4*n % 13, 3), (26, -n % 26, -8)),
                historical_13_12=SIGNED_BINS)


def wheel_part(d):
    core = d
    for p in (2, 3):
        while core % p == 0:
            core //= p
    return d//core, core


def gain(n, bins):
    return sum(weight*sigma for m, r, weight in bins for h, sigma in enumerate((1, 3, 4, 7), 1)
               if h*n % m == r)


def smooth_parts(limit):
    """Enumerate h=2^i·3^j and σ(h) using two geometric sums."""
    power_two = sum_two = 1
    while power_two <= limit:
        power_three = sum_three = 1
        while power_two*power_three <= limit:
            yield power_two*power_three, sum_two*sum_three
            power_three *= 3
            sum_three += power_three
        power_two *= 2
        sum_two += power_two


def reference_mass(cutoff, m, r):
    """Exact baseline through cutoff in a unit bin, including degree one if present."""
    if m <= 0 or not 0 <= r < m or gcd(r, m) != 1:
        raise ValueError('Expected a canonical invertible residue of a positive modulus')
    total = 0
    work = Counter()
    for h, weight in smooth_parts(cutoff):
        work['smooth_parts'] += 1
        if gcd(h, m) != 1:
            continue
        subtotal = 0
        for e, sign in ((1, 1), (2, -1), (3, -1), (6, 1)):
            if gcd(e, m) != 1:
                continue
            # u=e*v, and v starts at the least positive residue in the required class.
            first = (r*pow(h*e, -1, m)-1) % m + 1
            last = cutoff//(h*e)
            count = (last-first)//m+1 if first <= last else 0
            progression_sum = count*first + m*count*(count-1)//2
            subtotal += sign*(e*progression_sum+count)
            work['arithmetic_progressions'] += 1
        # At u=1 the reference is one; u+1 counted it as two.
        total += weight*(subtotal - int(h % m == r))
    return total, dict(work)


def evaluate(targets):
    """Read exact masses from one shared sigma sieve. Targets need no supplied prime factors."""
    ordered = sorted(set(targets))
    choices = {n: rules(n) for n in ordered}
    cutoff = 4*ordered[-1]
    sigma = divisor_sums(cutoff)
    composite = {m: [0]*m for m in PERIODS}
    centered = {m: [0]*m for m in PERIODS}
    result = {}
    work = Counter(maximum_degree=cutoff, sieve_additions=sum(cutoff//d for d in range(1, cutoff+1)),
                   wheel_decompositions=cutoff-1, target_inputs=len(choices))
    index = 0
    for d in range(2, cutoff+1):
        h, u = wheel_part(d)
        # Subtract the reference from every degree without testing primality. At
        # a prime u or at u=1 this is exactly zero, and at u=n the excess is p+q.
        excess = sigma[d] - sigma[h]*(u+1 if u != 1 else 1)
        if excess:
            # The uncentered comparison keeps σ(d) from every composite core,
            # exactly the convention of the retrospective 437 experiment.
            for m in PERIODS:
                residue = d % m
                composite[m][residue] += sigma[d]
                centered[m][residue] += excess
            work['nonzero_degrees'] += 1
        n = ordered[index]
        if d == 4*n:
            readings = {}
            for name, bins in choices[n].items():
                readings[name] = dict(bins=bins, gain=gain(n, bins),
                                      composite=sum(w*composite[m][r] for m, r, w in bins),
                                      centered=sum(w*centered[m][r] for m, r, w in bins))
            if n in CONTROLS:
                for reading in readings.values():
                    reference = full = 0
                    progressions = Counter()
                    for m, r, w in reading['bins']:
                        ref, counts = reference_mass(4*n, m, r)
                        reference += w*ref
                        progressions.update(counts)
                        full += w*sum(sigma[k] for k in range(r or m, 4*n+1, m))
                    if full-reference != reading['centered']:
                        raise ArithmeticError('Progression baseline disagrees with the degreewise reference')
                    reading.update(signed_full_sigma=full, reference=reference, reference_work=dict(progressions))
            result[n] = readings
            index += 1
    work['paired_histogram_additions'] = 2*len(PERIODS)*work['nonzero_degrees']
    return result, dict(work)


def score(n, readings, expected):
    """The independently known factors enter only after the rule and its exact observations."""
    p, q = expected
    s = p+q
    w = readings['gain']
    raw_other = readings['composite'] - w*(n+s+1)
    centered_other = readings['centered'] - w*s
    return dict(n=n, gain=w, raw_other=raw_other, centered_other=centered_other,
                estimate=Fraction(readings['centered'], w) if w else None,
                relative_error=Fraction(abs(centered_other), abs(w)*s) if w else None)


def summary(rows):
    if not rows:
        return dict(count=0)
    closest = min(rows, key=lambda x: (abs(x['raw_other']), x['n']))
    ratios = [r['relative_error'] for r in rows]
    return dict(count=len(rows), original_other_zero=sum(r['raw_other'] == 0 for r in rows),
                original_other_negative=sum(r['raw_other'] < 0 for r in rows),
                closest_original_other=dict(n=str(closest['n']), gain=closest['gain'],
                                            signed_sigma_mass=closest['raw_other']),
                centered_other_zero=sum(r['centered_other'] == 0 for r in rows),
                unique_nearest_even_correct=sum(abs(r['centered_other']) < abs(r['gain']) for r in rows),
                nearest_even_tie_at_true_sum=sum(abs(r['centered_other']) == abs(r['gain']) for r in rows),
                absolute_error_below_true_sum=sum(x < 1 for x in ratios),
                relative_sum_error=dict(minimum=str(min(ratios)), median=str(median(ratios)),
                                        maximum=str(max(ratios))))


def population(primes):
    return {p*q: (p, q) for p, q in combinations(primes, 2) if (p*q) % 13}


def study():
    small = population((5, 7, 11, 13, 17, 19, 23, 29, 31))
    nine = population([n for n in range(256, 512) if all(n%d for d in range(2, isqrt(n)+1))])
    factors = {**small, **nine, 437: (19, 23), 3713: (47, 79)}
    observations, work = evaluate(factors.keys())
    checked = {n: {name: score(n, reading, factors[n]) for name, reading in choices.items()}
               for n, choices in observations.items()}
    populations = {}
    for cohort, inputs in [('small', small), ('nine_bit', nine)]:
        stats = {}
        for name in rules(77):
            rows = [checked[n][name] for n in inputs if checked[n][name]['gain']]
            stats[name] = summary(rows)
        populations[cohort] = dict(total_inputs=len(inputs), nonzero_gain_by_rule=stats)
    historic = [checked[n]['historical_13_12'] for n in nine]
    groups = dict(gain_seven=summary([r for r in historic if r['gain'] == 7]),
                  same_residues_as_437=summary([r for r in historic if r['n'] % 156 == 437 % 156]))
    controls = []
    for n in CONTROLS:
        rows = []
        for name, reading in observations[n].items():
            info = checked[n][name]
            rows.append(dict(rule=name, bins=[list(b) for b in reading['bins']], gain=info['gain'],
                             signed_composite_sigma_mass=reading['composite'],
                             signed_full_sigma_mass=reading['signed_full_sigma'],
                             signed_reference_mass=reading['reference'],
                             reference_work=reading['reference_work'],
                             original_off_target_sigma_mass=info['raw_other'],
                             signed_centered_mass=reading['centered'],
                             centered_off_target_mass=info['centered_other'],
                             sum_estimate=str(info['estimate']) if info['gain'] else None))
        controls.append(dict(n=str(n), expected_factors=[str(x) for x in factors[n]],
                             true_sum=sum(factors[n]), observations=rows))
    return dict(selection='The opposite unit bins +4N and −4N modulo 13 use weights +1 and −1. '
                'The nested rule uses +3 at 4N modulo 13 and −8 at −N modulo 26. Both rules were '
                'fixed before measuring any outcomes. The 13:6 minus 12:7 control was selected '
                'retrospectively at 437 and then applied unchanged.',
                units='The original off-target mass is a signed weighted sum of sigma(h)*sigma(u) '
                'over composite u other than N. The centered off-target mass replaces sigma(u) by '
                'sigma(u)−u−1. Dividing that error by the target gain gives the signed error in '
                'the prime-sum estimate. Relative error divides its absolute value by p+q. '
                'Unique nearest-even counts are retrospective comparisons with the true sum, '
                'using exact, unrounded bin readings and no estimated error bound.',
                work=work, cohorts=populations, historical_nine_bit_subgroups=groups, controls=controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='replay the census against the saved receipt')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Unit-bin bias census differs from the saved receipt')
        print('Verified fixed unit-bin and historical-rule comparisons on 28 small and 903 nine-bit products.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
