"""Evaluate proper-divisor prefixes via dyadic blocks and exact affine floor moments.

Richard Sladkey (https://arxiv.org/abs/1206.3369) counts unweighted lattice
points. The dyadic blocks and weighted sums below are independent of his
implementation. They use this repository's continued-fraction convergents.
An optional check compares the three fused moments with its binomial moments.
"""
import argparse
import json
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
from statistics import median
from time import process_time_ns

from experiments import modular_divisor_prefix as modular
from experiments.continued_square import convergents
from experiments.divisor_alias_interval import split_from_sum
from experiments.divisor_grid_census import direct_factor
from experiments.quotient_search import Strip, Work

RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "grouped-reciprocal-prefix.json"


class MomentTable(Strip):
    """Only the (i,y) binomial-floor moments are needed from the existing strip evaluator."""

    def __init__(self, costs):
        self.work = Work()
        self.memo = {}
        self.costs = costs

    def _basis(self, length, mod, a, b, r, s):
        if length and s:
            self.costs['moment_divmods'] += 2
            self.costs['moment_height_quotients'] += int(0 <= a < mod and 0 <= b < mod)
        return super()._basis(length, mod, a, b, r, s)


def ceil_cuberoot(d, work):
    lo, hi = 0, 1 << ((d.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi) // 2
        work['cube_root_tests'] += 1
        if mid**3 < d:
            lo = mid + 1
        else:
            hi = mid
    return lo


def block_slope(d, a, width, work):
    """Choose the last allowed convergent and retain its immediate predecessor."""
    den = a * a
    p, q = 1, 0
    for u, v in convergents(d, den):
        work['cf_divmods'] += 1
        if v > width:
            break
        parent_p, parent_q = p, q
        p, q = u, v
    # Explicit certificate for this choice of slope.
    if abs(p * den - q * d) * width > den or not 1 <= q <= width:
        raise ArithmeticError('Invalid rational approximation')
    return p, q, parent_p, parent_q


def level_bounds(d, a, b, p, q, work):
    """Bound the integer levels on a scheduled block using convexity."""
    qd = q * d
    k0 = p * a + qd // a
    k1 = p * b + qd // b
    work['level_endpoint_quotients'] += 2
    # Convexity gives the maximum at an endpoint. The minimum can be interior.
    high = max(k0, k1)
    if p * a * a >= qd or p * b * b <= qd:
        low = min(k0, k1)
    else:
        low = max(k0 - 1, isqrt(4 * p * qd))
        work['level_square_roots'] += 1
    if not k0 - 1 <= low <= high <= k0 + 2:
        raise ArithmeticError('Level range exceeds certified span')
    return low, high


def strict_sublevel(d, a, b, p, q, c, work):
    """Clip the integer solutions of p*x+q*d/x<c to [a,b]."""
    disc = c * c - 4 * p * q * d
    if disc <= 0:
        return None
    # Strict inequality includes neither endpoint when disc is a perfect square.
    z = isqrt(disc - 1)
    work['level_square_roots'] += 1
    left = max(a, -((z - c) // (2 * p)))
    right = min(b, (c + z) // (2 * p))
    work['threshold_endpoint_quotients'] += 2
    return (left, right) if left <= right else None


def runs(d, a, b, width, work):
    """Partition a dyadic block into runs with constant floor(p*x + q*d/x)."""
    p, q, _, _ = block_slope(d, a, width, work)
    low, high = level_bounds(d, a, b, p, q, work)
    changes = Counter()
    for c in range(low + 1, high + 1):
        work['tested_thresholds'] += 1
        inside = strict_sublevel(d, a, b, p, q, c, work)
        if inside is not None:
            left, right = inside
            changes[left] -= 1
            changes[right + 1] += 1
    last, level = a, high
    for x in sorted(changes):
        shift = changes[x]
        if not shift:
            continue
        if last < x:
            yield last, x - 1, level, p, q
        level += shift
        last = x
    if last <= b:
        yield last, b, level, p, q


def floor_moments(n, m, a, b, work):
    """Return sums of y, i*y and y², y=floor((a*i+b)/m), 0≤i<n."""
    if n == 0:
        return 0, 0, 0
    work['fused_states'] += 1
    tilt, reduced_a = divmod(a, m)
    base, reduced_b = divmod(b, m)
    height = (reduced_a * (n - 1) + reduced_b) // m
    work['moment_divmods'] += 2
    work['moment_height_quotients'] += 1
    ix = n * (n - 1) // 2
    ix2 = n * (n - 1) * (2 * n - 1) // 6
    g0 = g1 = g2 = 0
    if height:
        work['moment_transposes'] += 1
        # h(j) is the first coordinate i with the reduced floor at least j+1.
        h0, h1, h2 = floor_moments(height, reduced_a, m, m - reduced_b + reduced_a - 1, work)
        g0 = n * height - h0
        g1 = ix * height - (h2 - h0) // 2
        g2 = n * height**2 - 2 * h1 - h0
    return (g0 + tilt * ix + base * n,
            g1 + tilt * ix2 + base * ix,
            g2 + tilt**2 * ix2 + 2 * tilt * base * ix + base**2 * n + 2 * tilt * g1 + 2 * base * g0)


def segment_mass(left, right, k, p, q, work, existing=False):
    n = right - left + 1
    args = (n, q, -p, k - p * left)
    if existing:
        table = MomentTable(work)
        y = table.basis(*args, 0, 1)
        iy = table.basis(*args, 1, 1)
        y2 = 2 * table.basis(*args, 0, 2) + y
        work['generic_states'] += table.work.moment_states
    else:
        y, iy, y2 = floor_moments(*args, work)
    i1 = n * (n - 1) // 2
    i2 = n * (n - 1) * (2 * n - 1) // 6
    sx = n * left + i1
    sx2 = n * left**2 + 2 * left * i1 + i2
    return left * y + iy + (y2 + y - 3 * sx2 + sx) // 2


def threshold_inverse(p, q, work):
    """Return gcd, reduced period, and an inverse of p/g modulo q/g."""
    work['slope_setups'] += 1
    if q == 1:
        return 1, 1, 0
    # The final Bezout coefficient u satisfies u*(p/g) = 1 modulo q/g.
    old_r, r = p, q
    old_u, u = 1, 0
    while r:
        digit, rem = divmod(old_r, r)
        old_r, r = r, rem
        old_u, u = u, old_u - digit * u
        work['inverse_divmods'] += 1
    if old_r == 1:
        return 1, q, old_u
    work['correction_quotients'] += 1
    return old_r, q // old_r, old_u


def lane_mass(a, b, p, q, c, step, residue, work):
    """Sum x+(c-p*x)/q on a compatible residue class in inclusive [a,b]."""
    if a > b:
        return 0
    work['exterior_intervals'] += 1
    if step == 1:
        first, count = a, b - a + 1
    else:
        first = a + (residue - a) % step
        work['correction_quotients'] += 1
        if first > b:
            return 0
        count = (b - first) // step + 1
        work['correction_quotients'] += 1
    work['nonempty_progressions'] += 1
    work['progression_coordinates'] += count
    sx = count * first + step * (count * (count - 1) // 2)
    numerator = count * c + (q - p) * sx
    if q == 1:
        return numerator
    work['correction_quotients'] += 1
    return numerator // q


def threshold_block(d, a, b, p, q, low, high, work, existing=False, predecessor=None):
    """Sum a labelled block via one floor moment and at most two progressions per level.

    Levels use the orientation q>0. An equivalent signed presentation (-p,-q)
    uses the same labels. The caller supplies the enclosing level bounds.
    """
    if q < 0:
        p, q = -p, -q
    if p <= 0 or q <= 0 or a < 1 or b < a or low > high:
        raise ValueError('Expected positive slope and coordinates, nonempty interval and ordered levels')
    work['threshold_blocks'] += 1
    total = segment_mass(a, b, low, p, q, work, existing)
    if low == high:
        return total
    if predecessor is None:
        g, step, inv = threshold_inverse(p, q, work)
    else:
        parent_p, parent_q = predecessor
        det = p * parent_q - parent_p * q
        if abs(det) != 1:
            raise ArithmeticError('The supplied convergents have nonunit determinant')
        # p*(det*parent_q) - q*(det*parent_p) = det² = 1.
        g, step, inv = 1, q, parent_q if det == 1 else -parent_q
        work['slope_setups'] += 1
        work['determinant_checks'] += 1
    for c in range(low + 1, high + 1):
        work['tested_thresholds'] += 1
        reduced = c
        if g > 1:
            reduced, remainder = divmod(c, g)
            work['correction_quotients'] += 1
            if remainder:
                work['incompatible_thresholds'] += 1
                continue
        residue = reduced * inv
        inside = strict_sublevel(d, a, b, p, q, c, work)
        if inside is None:
            total += lane_mass(a, b, p, q, c, step, residue, work)
        else:
            left, right = inside
            total += lane_mass(a, left - 1, p, q, c, step, residue, work)
            total += lane_mass(right + 1, b, p, q, c, step, residue, work)
    return total


def direct_row(d, x):
    y = d // x
    return x * y + (y * (y + 1) - 3 * x * x + x) // 2


def grouped(d, modulus=None, existing=False, scalar_block=16, engine='runs'):
    """Evaluate a prefix using scalar short blocks and a selected grouped block engine."""
    if engine not in ('runs', 'thresholds', 'convergent_thresholds'):
        raise ValueError('Expected runs, thresholds or convergent_thresholds')
    if d < 0 or scalar_block < 1 or (modulus is not None and modulus <= 0):
        raise ValueError('Expected nonnegative cutoff, positive block limit and positive modulus')
    work = Counter()
    c = ceil_cuberoot(d, work)
    end = isqrt(d)
    work['degree_square_roots'] = 1
    total = 0
    for x in range(2, min(end, c - 1) + 1):
        total += direct_row(d, x)
        if modulus:
            total %= modulus
    work['initial_scalar_rows'] = max(0, min(end, c - 1) - 1)
    width = 1
    while width * c <= end and c:
        start = max(2, width * c)
        stop = min(end, 2 * width * c - 1)
        work['shells'] += 1
        if width <= scalar_block:
            # Each complete short block would choose the same scalar fallback.
            blocks = max(0, (stop - start + width) // width)
            work['blocks'] += blocks
            work['short_blocks'] += blocks
            work['short_shell_count_quotients'] += 1
            for x in range(start, stop + 1):
                total += direct_row(d, x)
                if modulus:
                    total %= modulus
            work['short_block_scalar_rows'] += max(0, stop - start + 1)
            width *= 2
            continue
        for a in range(start, stop + 1, width):
            b = min(a + width - 1, stop)
            work['blocks'] += 1
            if b - a + 1 <= scalar_block:
                work['short_blocks'] += 1
                for x in range(a, b + 1):
                    total += direct_row(d, x)
                    if modulus:
                        total %= modulus
                work['short_block_scalar_rows'] += b - a + 1
                continue
            if engine != 'runs':
                p, q, parent_p, parent_q = block_slope(d, a, width, work)
                predecessor = (parent_p, parent_q) if engine == 'convergent_thresholds' else None
                low, high = level_bounds(d, a, b, p, q, work)
                total += threshold_block(d, a, b, p, q, low, high, work, existing, predecessor)
                if modulus:
                    total %= modulus
                continue
            for left, right, k, p, q in runs(d, a, b, width, work):
                work['runs'] += 1
                total += segment_mass(left, right, k, p, q, work, existing)
                if modulus:
                    total %= modulus
        width *= 2
    moments = work['runs'] + work['threshold_blocks']
    work['accumulator_updates'] = work['initial_scalar_rows'] + work['short_block_scalar_rows'] + moments
    # Distinguish quotients with data-dependent denominators from halvings
    # and polynomial power sums with small, fixed denominators.
    work['variable_quotients_and_divmods'] = sum(work[key] for key in (
        'initial_scalar_rows', 'short_block_scalar_rows', 'cf_divmods',
        'level_endpoint_quotients', 'threshold_endpoint_quotients',
        'moment_divmods', 'moment_height_quotients', 'short_shell_count_quotients',
        'inverse_divmods', 'correction_quotients'))
    if not existing:
        work['small_fixed_quotients'] = (
            1 + work['cube_root_tests'] + work['initial_scalar_rows'] + work['short_block_scalar_rows']
            + 3 * moments + 2 * work['fused_states'] + work['moment_transposes'] + work['nonempty_progressions']
        )
    if modulus:
        work['accumulator_modulus_reductions'] = work['accumulator_updates']
    return total, work


def direct(d, modulus=None, batch_size=4096, storage=None):
    """Sum each reciprocal quotient with one multiplication, reducing every batch if requested.

    The terms independent of y sum to 2 - H²(H+1) for x=2,...,H. The
    accumulated variable part is doubled, so reduction is modulo 2m before
    the final exact halving. A chunked modular read never builds the complete
    prefix. The exact read has one chunk. Neither materializes a row array.
    """
    if d < 0 or batch_size < 1 or (modulus is not None and modulus <= 0):
        raise ValueError('Expected a nonnegative cutoff, positive modulus and positive batch size')
    h = isqrt(d)
    if h < 2:
        if storage is not None:
            storage.update(largest_scalar_accumulator_bits=0, scalar_final_correction_bits=0,
                           scalar_modulus_reductions=0)
        return 0
    correction = h * h * (h + 1) - 2
    twice_modulus = None if modulus is None else 2 * modulus
    stride = h if twice_modulus is None else batch_size
    total = 0
    largest = 0
    reductions = 0
    for start in range(2, h + 1, stride):
        stop = min(start + stride, h + 1)
        for x, odd in zip(range(start, stop), range(2 * start + 1, 2 * stop + 1, 2)):
            y = d // x
            total += y * (y + odd)
        if storage is not None:
            largest = max(largest, total.bit_length())
        if twice_modulus is not None:
            total %= twice_modulus
            reductions += 1
    total -= correction
    if twice_modulus is not None:
        total %= twice_modulus
        reductions += 1
    if storage is not None:
        storage.update(largest_scalar_accumulator_bits=largest,
                       scalar_final_correction_bits=correction.bit_length(),
                       scalar_modulus_reductions=reductions)
    return total // 2


def direct_doubled_row(d):
    """Literal doubled folded-row polynomial with only the final halving."""
    total = 0
    for x in range(2, isqrt(d) + 1):
        y = d // x
        total += 2 * x * y + y * y + y - 3 * x * x + x
    return total // 2


def holdout():
    """First two distinct 20-bit hash-derived primes with a full-width product."""
    candidates = []
    for i in range(10000):
        digest = sha256(f'grouped-prefix-holdout-v1:{i}'.encode()).digest()
        p = (2**19 + int.from_bytes(digest, 'big') % 2**19) | 1
        if p in candidates or any(p % k == 0 for k in range(3, isqrt(p) + 1, 2)):
            continue
        for q in candidates:
            if (p * q).bit_length() == 40:
                return tuple(sorted((p, q)))
        candidates.append(p)
    raise RuntimeError('Holdout selection exhausted')


def control(n, bits, m, scalar_block):
    exact = []
    residues = []
    costs = Counter()
    scalar_stats = Counter()
    for d in (n - 1, n):
        full, _ = grouped(d, scalar_block=scalar_block)
        reduced, work = grouped(d, m, scalar_block=scalar_block)
        ordinary_space, modular_space = {}, {}
        reference = direct(d, storage=ordinary_space)
        scalar_residue = direct(d, m, storage=modular_space)
        if (full, reduced, scalar_residue) != (reference, reference % m, reference % m):
            raise ArithmeticError('Grouped prefix differs from the scalar folded evaluator')
        exact.append(full)
        residues.append(reduced)
        costs.update(work)
        scalar_stats['row_quotients'] += isqrt(d) - 1
        scalar_stats['row_products'] += isqrt(d) - 1
        scalar_stats['final_halvings'] += 1
        scalar_stats['modulus_reductions'] += modular_space['scalar_modulus_reductions']
        for key, space in [('exact_max_accumulator_bits', ordinary_space),
                           ('modular_max_accumulator_bits', modular_space)]:
            scalar_stats[key] = max(scalar_stats[key], space['largest_scalar_accumulator_bits'])
    s = modular.lift_sum(n, m, *residues, bits)
    factors = split_from_sum(n, s)
    trial, remainders = direct_factor(n, bits)
    if factors != trial or exact[1] - exact[0] != s:
        raise ArithmeticError('Adjacent prefix retrieval failed the independent product check')
    return dict(n=str(n), modulus=m, scalar_block_limit=scalar_block, ordinary_prefixes=list(map(str, exact)),
                residues=residues, recovered_sum=s, factors=list(map(str, factors)),
                grouped_work_for_two_modular_prefixes=dict(costs),
                optimized_scalar_work_for_two_modular_prefixes=dict(scalar_stats),
                direct_folded_rows=sum(isqrt(d) - 1 for d in (n - 1, n)), trial_remainders=remainders)


def study():
    worked = control(32881, 8, 7, 1)
    exact, oracle = modular.check_oracle([dict(n=worked['n'], modulus=7, prefix_residues=worked['residues'])])
    if list(map(str, exact[32881])) != worked['ordinary_prefixes']:
        raise ArithmeticError('Independent divisor-sum sieve disagrees with the worked example')
    reference, work = grouped(32881, existing=True, scalar_block=1)
    if str(reference) != worked['ordinary_prefixes'][-1]:
        raise ArithmeticError('Existing binomial floor moments disagree with the fused recurrence')
    p, q = holdout()
    held = control(p * q, 20, 2**15 - 1, 16)
    if held['factors'] != [str(p), str(q)]:
        raise ArithmeticError('Recovered split disagrees with the holdout labels')
    return dict(method='Each folded row weights both divisor orders and counts the diagonal once. '
                'Dyadic blocks use exact quadratic inequalities to partition rational floor levels. '
                'Three integer floor moments sum each run. The grouped modular reads reduce the running '
                'prefix after each update. Individual moments and geometry use exact integers. The '
                'scalar reference sums y(y+2x+1) per row, applies a closed polynomial correction and '
                'halves once. Its modular reads reduce modulo 2m every 4096 rows and before halving.',
                selection='The eight-bit worked control uses grouping for blocks longer than one. '
                'The holdout uses the first distinct hash-derived twenty-bit primes giving a forty-bit '
                'product, seed grouped-prefix-holdout-v1. Its two prefix evaluators receive only the '
                'cutoffs and modulus. Blocks of width at most 16 use scalar rows.',
                worked=worked, holdout=held, worked_degree_sieve=oracle,
                worked_existing_moments=dict(work))


def timings():
    """Median of three interleaved CPU readings, including every Python operation."""
    out = []
    modulus = 2**15 - 1
    for bits in (44, 48, 49, 52):
        d = 2**(bits - 1) + 2027
        methods = {
            'scalar_literal_polynomial': lambda: direct_doubled_row(d),
            'scalar_exact': lambda: direct(d),
            'grouped_exact': lambda: grouped(d)[0],
            'scalar_mod_batches_4096': lambda: direct(d, modulus),
            'grouped_mod_each_update': lambda: grouped(d, modulus)[0],
        }
        times = {key: [] for key in methods}
        values = {}
        for repetition in range(3):
            keys = list(methods)
            # Rotate the order so the first reading changes across replicates.
            for key in keys[repetition:] + keys[:repetition]:
                start = process_time_ns()
                values[key] = methods[key]()
                times[key].append(process_time_ns() - start)
        reference = values['scalar_exact']
        if any(value != (reference % modulus if '_mod_' in key else reference)
               for key, value in values.items()):
            raise ArithmeticError('Profile agreement failed')
        _, work = grouped(d)
        exact_storage = {}
        batch_storage = {}
        direct(d, storage=exact_storage)
        direct(d, modulus, storage=batch_storage)
        out.append(dict(
            cutoff=str(d), bits=bits, modulus=modulus, scalar_rows=isqrt(d) - 1,
            grouped_variable_quotients=work['variable_quotients_and_divmods'],
            grouped_square_roots=work['level_square_roots'] + work['degree_square_roots'],
            grouped_accumulator_updates=work['accumulator_updates'],
            scalar_exact_storage=exact_storage, scalar_mod_batch_storage=batch_storage,
            cpu_seconds_median={key: round(median(samples) / 1e9, 6)
                                for key, samples in times.items()},
        ))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--timings', action='store_true')
    args = parser.parse_args()
    if args.timings:
        print(json.dumps(timings(), indent=2))
        return
    data = study()
    if args.check:
        if data != json.loads(RECEIPT.read_text()):
            raise SystemExit('Grouped reciprocal prefix receipt differs from replay')
        print('Verified grouped and scalar prefixes, modular retrieval, and independent small oracle.')
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
