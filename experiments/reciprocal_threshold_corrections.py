"""Replay and optionally time the exact block engines on the same cutoffs."""

import argparse
import json
from collections import Counter
from math import isqrt
from pathlib import Path
from statistics import median
from time import process_time_ns

from experiments import grouped_reciprocal_prefix as prefix


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'reciprocal-threshold-corrections.json'
COMMON = ('initial_scalar_rows', 'short_block_scalar_rows', 'accumulator_updates',
          'fused_states', 'tested_thresholds', 'level_square_roots', 'degree_square_roots',
          'variable_quotients_and_divmods', 'small_fixed_quotients', 'accumulator_modulus_reductions')
CORRECTIONS = ('slope_setups', 'determinant_checks', 'inverse_divmods', 'correction_quotients',
               'incompatible_thresholds', 'exterior_intervals', 'nonempty_progressions',
               'progression_coordinates')


def control(n, modulus, scalar_block):
    totals = {engine: Counter() for engine in ('runs', 'thresholds', 'convergent_thresholds')}
    exact, residues = [], []
    for d in (n - 1, n):
        value = prefix.direct(d)
        residue = prefix.direct(d, modulus)
        if residue != value % modulus:
            raise ArithmeticError('The two scalar readings disagree')
        for engine, cost in totals.items():
            full, _ = prefix.grouped(d, scalar_block=scalar_block, engine=engine)
            reduced, work = prefix.grouped(d, modulus, scalar_block=scalar_block, engine=engine)
            if (full, reduced) != (value, residue):
                raise ArithmeticError(f'{engine} disagrees with the optimized scalar evaluator')
            cost.update(work)
        exact.append(str(value))
        residues.append(residue)
    out = {}
    for engine, work in totals.items():
        fields = COMMON + (('runs',) if engine == 'runs' else ('threshold_blocks',) + CORRECTIONS)
        out[engine] = {key: work[key] for key in fields}
    return dict(product=str(n), modulus=modulus, scalar_block_limit=scalar_block,
                ordinary_prefixes=exact, modular_prefixes=residues,
                scalar_rows=sum(isqrt(d) - 1 for d in (n - 1, n)), modular_work=out)


def worked_block():
    """Show the congruence and active intervals for the checked Lean block."""
    d, p, q, a, b, low, high = 1200, 5, 3, 23, 30, 268, 271
    g, step, inv = prefix.threshold_inverse(p, q, Counter())
    increments = []
    for c in range(low + 1, high + 1):
        window = prefix.strict_sublevel(d, a, b, p, q, c, Counter())
        intervals = [(a, b)] if window is None else [(a, window[0] - 1), (window[1] + 1, b)]
        residue = (inv * (c // g)) % step
        lanes = []
        for start, end in intervals:
            if start > end:
                continue
            work = Counter()
            mass = prefix.lane_mass(start, end, p, q, c, step, residue, work)
            lanes.append(dict(interval=[start, end], hits=work['progression_coordinates'], doubled_mass=2 * mass))
        increments.append(dict(level=c, residue=residue, step=step, lanes=lanes))
    base = 2 * prefix.segment_mass(a, b, low, p, q, Counter())
    total = 2 * prefix.threshold_block(d, a, b, p, q, low, high, Counter())
    if total != base + sum(lane['doubled_mass'] for row in increments for lane in row['lanes']):
        raise ArithmeticError('The displayed threshold increments do not reconstruct the block')
    if total != 2 * sum(prefix.direct_row(d, x) for x in range(a, b + 1)):
        raise ArithmeticError('The worked threshold block disagrees with direct rows')
    return dict(cutoff=d, slope=[p, q], interval=[a, b], base_level=low,
                base_doubled_mass=base, thresholds=increments, doubled_mass=total)


def study():
    d, start, width = 2**24 - 5, 3072, 12
    p, q, parent_p, parent_q = prefix.block_slope(d, start, width, Counter())
    det = p * parent_q - parent_p * q
    if abs(det) != 1 or p * (det * parent_q) - q * (det * parent_p) != 1:
        raise ArithmeticError('The worked slope failed its determinant and inverse identities')
    certificate = dict(cutoff=d, block_start=start, width=width, slope=[p, q],
                       predecessor=[parent_p, parent_q], determinant=det, inverse=det * parent_q)
    p, q = prefix.holdout()
    return dict(
        selection='Reuse both adjacent cutoffs of the published 32881 worked control and the original '
                  '40-bit holdout selected by the grouped-prefix-holdout-v1 seed. Each engine receives '
                  'the cutoff and optional modulus. Counts combine both modular reads for each product.',
        method='On each non-scalar block, one Euclidean floor-moment evaluation sums its lowest level. '
               'A compatible threshold adds (count*c + (q-p)*sum_x)/q on at most two progressions. '
               'The reduced step is q/gcd(p,q). The signed Bezout inverse and gcd come from one shared '
               'extended Euclidean traversal when thresholds exist. A unit denominator uses direct '
               'arithmetic. The convergent_thresholds variant retains the predecessor a/b and checks '
               'delta=p*b-a*q is +1 or -1. Then p*(delta*b)-q*(delta*a)=1, so the signed inverse '
               'delta*b requires no second Euclidean traversal. No individual correction '
               'coordinates are visited.',
        accounting='Variable quotients include CF slope selection, endpoint divisions, moment recursion, '
                   'the counted inverse divmods and correction quotients or remainders. The accumulator '
                   'reduces once per scalar row or completed run/block. Square roots and small constant '
                   'divisions are separate. Each determinant check uses two multiplications, subtraction and '
                   'comparison with the two units. Progression coordinates count hits algebraically including '
                   'multiplicity across distinct thresholds. The integer and scalar validation work is separate.',
        worked_block=worked_block(), convergent_example=certificate,
        controls=[control(32881, 7, 1), control(p * q, 2**15 - 1, 16)],
    )


def timings(exact=False):
    p, q = prefix.holdout()
    modulus = None if exact else 2**15 - 1
    rows = []
    for d in (p * q, 2**43 + 2027, 2**47 + 2027, 2**51 + 2027):
        methods = {
            'runs': lambda: prefix.grouped(d, modulus, engine='runs')[0],
            'thresholds': lambda: prefix.grouped(d, modulus, engine='thresholds')[0],
            'convergent_thresholds': lambda: prefix.grouped(d, modulus, engine='convergent_thresholds')[0],
            'scalar': lambda: prefix.direct(d, modulus),
        }
        results = {}
        samples = {key: [] for key in methods}
        keys = list(methods)
        for repetition in range(3):
            for key in keys[repetition:] + keys[:repetition]:
                start = process_time_ns()
                results[key] = methods[key]()
                samples[key].append(process_time_ns() - start)
        if len(set(results.values())) != 1:
            raise ArithmeticError('Timed evaluators disagreed')
        rows.append(dict(cutoff=str(d), bits=d.bit_length(), modulus=modulus,
                         cpu_seconds_median={key: round(median(times) / 1e9, 6)
                                             for key, times in samples.items()}))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--check', action='store_true')
    group.add_argument('--timings', choices=('exact', 'modular'))
    args = parser.parse_args()
    if args.timings:
        print(json.dumps(timings(exact=args.timings == 'exact'), indent=2))
        return
    sample = study()
    if args.check:
        if sample != json.loads(RECEIPT.read_text()):
            raise SystemExit('The threshold correction replay differs from its receipt')
        print('Verified all block engines against the exact and modular scalar prefixes.')
    else:
        print(json.dumps(sample, indent=2))


if __name__ == '__main__':
    main()
