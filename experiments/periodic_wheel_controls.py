"""Exact controls for signed divisor-sum cancellation and moving degree cutoffs."""

import argparse
import json
from collections import Counter
from math import isqrt
from pathlib import Path

from experiments import coupled_divisor_bins as coupled


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'periodic-wheel-controls.json'
SIGNED_BINS = ((13, 6, 1), (12, 7, -1))


def divisor_sums(limit):
    """Sieve actual values for the retrospective check, including the target."""
    sigma = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            sigma[n] += d
    return sigma


def signed_control(n):
    terms, _ = coupled.prepare(n)
    sigma = divisor_sums(4*n)
    signed = Counter()
    bins = []
    observed = known = 0
    for period, residue, weight in SIGNED_BINS:
        rows, constants = coupled.grid_rows(terms, period, Counter())
        row = rows[residue]
        actual_bin = coupled.histogram(n, period)[0][residue]
        nuisance_mass = sum(coef * sigma[x] for x, coef in row.items() if x != n)
        if constants[residue] + row[n]*sigma[n] + nuisance_mass != actual_bin:
            raise AssertionError('Wheel decomposition disagrees with the ordered divisor pairs')
        for x, coef in row.items():
            signed[x] += weight * coef
        known += weight * constants[residue]
        observed += weight * actual_bin
        bins.append(dict(period=period, residue=residue, weight=weight, actual_bin=actual_bin,
                         target_weight=row[n], other_composite_sigma_mass=nuisance_mass))
    target_weight = signed.pop(n, 0)
    contributions = [coef * sigma[x] for x, coef in signed.items() if coef]
    pos = [v for v in contributions if v > 0]
    neg = [v for v in contributions if v < 0]
    return dict(n=str(n), cutoff=4*n, bins=bins, target_weight=target_weight,
                observed_difference=observed, known_difference=known, target_sigma=sigma[n],
                other_nonzero_core_count=len(contributions), positive_core_count=len(pos),
                negative_core_count=len(neg), positive_mass=sum(pos), negative_mass=sum(neg),
                net_other_composite_mass=sum(contributions))


def unit_prefix(d):
    """At z=1, rows a<b carry a+b and diagonal rows carry a."""
    total = 0
    for a in range(2, isqrt(d) + 1):
        top = d // a
        total += a + (top-a)*a + (top*(top+1) - a*(a+1))//2
    return total


def cutoff_control():
    n, m = 41989, 5
    wheel = 6*m
    step = wheel*(wheel+1)
    residue = (wheel+1)*(n % wheel)
    nearest = residue + step*((n-1-residue)//step)
    cores = list(range(nearest, 4*n//5, -step))
    cuts = (nearest-1, nearest, n-1, n, 4*n)
    # All these cores have only multipliers 1,2,3,4 under the largest cutoff.
    # Count the actual rows at each cutoff from the public wheel decomposition.
    core_set = set(cores) | {n}
    selected = []
    work = Counter()
    for degree in range(2, 4*n+1):
        x, gain = coupled.wheel(degree, work)
        if x in core_set:
            selected.append((degree, x, gain))
    cut_rows = []
    for d in cuts:
        rows = {x: [0] * m for x in core_set}
        for degree, x, gain in selected:
            if degree <= d:
                rows[x][degree % m] += gain
        same = [x for x in cores if rows[x] == rows[n]]
        cut_rows.append(dict(cutoff=d, target_column=rows[n], identical_core_count=len(same)))
    before, at = unit_prefix(n-1), unit_prefix(n)
    return dict(n=str(n), period=m, progression_step=step, nearest_core=nearest,
                top_fifth_progression_size=len(cores), cuts=cut_rows,
                prefix_before=before, prefix_at=at, prefix_difference=at-before,
                changed_folded_rows=[a for a in range(2, isqrt(n)+1) if n//a != (n-1)//a],
                rows_per_prefix=[isqrt(n-1)-1, isqrt(n)-1])


def study():
    return dict(
        selection='The 437 bin pair was selected retrospectively by comparing actual divisor '
                  'sums. The same two bins are reused at 3713, which is congruent to 437 '
                  'modulo both periods. Every reported bin is independently evaluated from '
                  'all ordered proper divisor pairs through degree 4N.',
        signed_controls=[signed_control(n) for n in (437, 3713)],
        variable_cutoff=cutoff_control(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Periodic wheel controls differ from the checked-in receipt')
        print('Verified the two actual signed-bin differences and the five degree cutoffs.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
