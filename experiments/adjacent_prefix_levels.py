"""Check adjacent prefix readings against independent lattice counts and exact block roots."""

import argparse
import json
from collections import Counter
from itertools import accumulate
from math import isqrt
from pathlib import Path

from experiments.gap_coverage import primes_through
from experiments.grouped_reciprocal_prefix import block_slope, ceil_cuberoot
from experiments.periodic_wheel_controls import divisor_sums


LIMIT = 4096
CONTROLS = (437, 493)
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'adjacent-prefix-levels.json'


def lattice_counts(limit):
    """Enumerate two-dimensional shells, then convolve two signed ordered pairs."""
    wedge_shell = [0] * (limit + 1)
    two_shell = [0] * (limit + 1)
    for x in range(-isqrt(limit), isqrt(limit) + 1):
        ymax = isqrt(limit - x*x)
        for y in range(-ymax, ymax + 1):
            degree = x*x + y*y
            two_shell[degree] += 1
            if 0 < x < y:
                wedge_shell[degree] += 1

    occupied = [(n, count) for n, count in enumerate(two_shell) if count]
    four_shell = [0] * (limit + 1)
    products = 0
    for a, left in occupied:
        for b, right in occupied:
            if a + b > limit:
                break
            four_shell[a+b] += left * right
            products += 1
    four_shell[0] -= 1  # Exclude the four-dimensional origin from every prefix.
    return list(accumulate(wedge_shell)), list(accumulate(four_shell)), {
        'signed_ordered_disk_points': sum(two_shell), 'occupied_pair_norms': len(occupied),
        'four_shell_convolution_products': products,
    }


def root_scan(n, factor_width):
    """Visit every common row in the promised width, using public n and width only."""
    low = 1 << (factor_width - 1)
    high = min(isqrt(n-1), 2*low-1)
    work = Counter()
    cutoff = ceil_cuberoot(n, work)
    found = []
    for x in range(low, min(cutoff, high+1)):
        work['initial_trial_remainders'] += 1
        if n % x == 0:
            found.append(x)

    row = max(cutoff, low)
    while row <= high:
        width = 1 << ((row//cutoff).bit_length()-1)
        start = row//width * width
        stop = min(start + width-1, high)
        p, q, _, _ = block_slope(n, start, width, work)
        base = p*start + q*n//start
        work['blocks'] += 1
        work['level_base_quotients'] += 1
        for c in range(base-1, base+3):
            r = isqrt(max(0, c*c-4*p*q*n))
            work['level_square_roots'] += 1
            choices = {(c-r)//(2*p), (c+r)//(2*p)}
            work['rounded_quotients'] += 2
            for x in choices:
                if not row <= x <= stop:
                    continue
                work['in_block_exactness_checks'] += 1
                if p*x*x + q*n != c*x:
                    continue
                work['partner_remainders'] += 1
                if (c-p*x) % q == 0:
                    found.append(x)
        row = stop+1
    return sorted(found), work


def study(limit=LIMIT):
    if limit < 4:
        raise ValueError('The census must include the first semiprime 4')
    sigma = divisor_sums(limit)
    full = list(accumulate(sigma))
    proper = list(accumulate(0 if n < 2 else s-n-1 for n, s in enumerate(sigma)))
    wedge, four_ball, geometry_cost = lattice_counts(limit)
    for n, full_sum in enumerate(full):
        a, b, c = isqrt(n), isqrt(n//2), isqrt(n//4)
        if full_sum % 4 != (a + 3*b + 2*c + 2*wedge[n]) % 4:
            raise AssertionError(f'Wedge mod-four reading differs at {n}')
        if full_sum % 8 != (four_ball[n] % 64//8 + 4*(c + isqrt(n//8))) % 8:
            raise AssertionError(f'Four-ball mod-eight reading differs at {n}')
        if n and full_sum + 1 != proper[n] + n*(n+1)//2 + n:
            raise AssertionError(f'Proper divisor correction differs at {n}')

    primes = primes_through(limit//2)
    classes = Counter()
    scan_work = Counter()
    baseline_trials = 0
    controls = []
    for i, p in enumerate(primes):
        if p*p > limit:
            break
        for q in primes[i:]:
            n = p*q
            if n > limit:
                break
            jump = proper[n] - proper[n-1]
            if jump != (p if p == q else p+q):
                raise AssertionError(f'Proper-divisor jump differs at {n}')
            if p == q:
                classes['prime_squares'] += 1
                continue
            if p == 2:
                classes['distinct_even'] += 1
                continue
            wedge_jump = wedge[n] - wedge[n-1]
            expected_growth = 2 if p % 4 == q % 4 == 1 else 0
            if wedge_jump != expected_growth or (jump-n-1) % 4:
                raise AssertionError(f'Wedge boundary or public mod-four jump differs at {n}')
            agrees = (jump-n-1) % 8 == 0
            if agrees != (n % 4 == 3 or wedge_jump > 0):
                raise AssertionError(f'Mod-eight branch differs at {n}')
            branch = 'public_mod8' if n % 4 == 3 else 'wedge_grows' if wedge_jump else 'wedge_flat'
            classes[branch] += 1

            if p.bit_length() != q.bit_length():
                continue
            # Width is promised. Neither the chosen slope nor its levels read p or q.
            roots, work = root_scan(n, p.bit_length())
            if roots != [p] or sum(x+n//x for x in roots) != jump:
                raise AssertionError(f'Wrong common-row mass at {n}')
            classes['same_width_distinct_odd_root_scans'] += 1
            scan_work.update(work)
            # The lower endpoint is even, and both primes here are odd.
            odd_trials = (p - (1 << (p.bit_length()-1)) + 1)//2
            baseline_trials += odd_trials
            if n in CONTROLS:
                reps = []
                rows = isqrt(n//2)
                for x in range(1, rows+1):
                    y = isqrt(n-x*x)
                    if x < y and x*x + y*y == n:
                        reps.append([x, y])
                controls.append(dict(n=n, factors=[str(p), str(q)], strict_representations=reps,
                                     wedge_counts=wedge[n-1:n+1], proper_readings=proper[n-1:n+1],
                                     four_ball_mod64=[b % 64 for b in four_ball[n-1:n+1]],
                                     wedge_rows_for_two_readings=isqrt((n-1)//2)+isqrt(n//2),
                                     boundary_rows_to_first_or_end=reps[0][0] if reps else rows,
                                     width_aware_odd_trials_to_hit=odd_trials,
                                     returned_coordinates=roots, full_root_scan_work=dict(work)))
    return dict(maximum=limit, geometric_prefix_cutoffs=limit+1, geometric_setup=geometry_cost,
                divisor_sieve_additions=sum(limit//d for d in range(1, limit+1)),
                semiprimes=sum(classes[key] for key in
                               ('prime_squares', 'distinct_even', 'wedge_grows', 'wedge_flat', 'public_mod8')),
                counts=dict(classes), same_width_full_scan_work=dict(scan_work),
                same_width_odd_trials_to_first_factor=baseline_trials,
                controls=sorted(controls, key=lambda row: row['n']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Adjacent prefix receipt differs from replay')
        print(f"Verified {result['geometric_prefix_cutoffs']} cutoffs and {result['semiprimes']} semiprimes.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
