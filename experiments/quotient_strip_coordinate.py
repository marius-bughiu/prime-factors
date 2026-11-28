"""Compare modular recovery of one factor coordinate with the line discriminant."""
import argparse
import json
import platform
from collections import Counter
from math import gcd
from statistics import median
from time import process_time_ns

from experiments.quotient_strip_farey import FIXTURE as FAREY_FIXTURE, public_controls, scan
from experiments.quotient_strip_levels import simple_odd, solve_levels
from experiments.quotient_strip_localization import holdout_cohort, ratio_cohort


FIXTURE = FAREY_FIXTURE.with_name('quotient-strip-coordinate.json')
METHODS = ('sqrt', 'coordinate', 'hybrid')
COMMON = ('strips', 'slope_certificate_checks', 'level_endpoint_divisions', 'exact_residue_tests', 'tested_levels')


def bezout(a, b, work, role):
    """Return g,s,t with s*a+t*b=g. Charge each Euclidean division."""
    work[role+'_extended_gcds'] += 1
    left, right = (1, 0), (0, 1)
    while b:
        quotient, remainder = divmod(a, b)
        work[role+'_euclidean_divmods'] += 1
        a, b = b, remainder
        left, right = right, (left[0]-quotient*right[0], left[1]-quotient*right[1])
    return a, left[0], left[1]


class CoordinateSolver:
    """Keep one pair of Bézout coefficients for the last requested direction."""

    def __init__(self, mode):
        self.mode = mode
        self.direction = None
        self.coefficients = None

    def slope_inverses(self, u, v, work):
        if self.direction != (u, v):
            if v == 1:
                coefficients = (0, 1)
            elif u == 1:
                coefficients = (1, 0)
            else:
                common, inv_u, inv_v = bezout(u, v, work, 'slope')
                if common != 1:
                    raise ArithmeticError('The Farey direction must be primitive')
                coefficients = (inv_u, inv_v)
            self.direction, self.coefficients = (u, v), coefficients
        return self.coefficients

    def progression(self, n, u, v, z, work, minimum=0):
        """Return None for an impossible line, or (residue, stride).

        A missing residue with positive stride requests the quadratic fallback.
        Only the gcd of the label and the line weight is used for rejection.
        """
        if u == 1:
            g, inv_z = 1, 0
        else:
            work['label_remainders'] += 1
            # If s*u+t*(z mod u)=g, then t*(z/g)=1 mod (u/g).
            g, _, inv_z = bezout(u, z%u, work, 'label')
        modulus, reduced_n = u, n
        if g > 1:
            work['nonunit_labels'] += 1
            reduced_n, remainder = divmod(n, g)
            work['nonunit_product_divmods'] += 1
            if remainder:
                work['gcd_rejections'] += 1
                return None
            modulus = u//g
            work['reduced_modulus_divisions'] += 1
        stride = modulus*v
        if stride < minimum:
            return None, stride
        inv_u, inv_v = self.slope_inverses(u, v, work)
        xv = 0
        if v > 1:
            xv = z*inv_u%v
            work['coordinate_remainders'] += 1
        if modulus == 1:
            return xv, stride
        xu = v*reduced_n*inv_z%modulus
        work['coordinate_remainders'] += 1
        if v == 1:
            return xu, stride
        # The cached inverse of v mod u also works at every divisor u/g.
        work['coordinate_remainders'] += 1
        return xv+v*((xu-xv)*inv_v%modulus), stride

    def __call__(self, n, a, b, u, v, z, work):
        width = b-a+1
        if self.mode == 'hybrid' and u*v < width:
            work['hybrid_sqrt_lines'] += 1
            yield from solve_levels(n, a, b, (u, v, z, z), False, work)
            return
        work['coordinate_sign_checks'] += 1
        if z*z < 4*u*v*n:
            work['tested_levels'] += 1
            return
        lane = self.progression(n, u, v, z, work, minimum=width if self.mode == 'hybrid' else 0)
        if lane is None:
            work['tested_levels'] += 1
            return
        residue, stride = lane
        if residue is None:
            work['hybrid_reduced_stride_fallbacks'] += 1
            work['hybrid_sqrt_lines'] += 1
            yield from solve_levels(n, a, b, (u, v, z, z), False, work)
            return
        work['tested_levels'] += 1
        work['coordinate_progressions'] += 1
        if stride == 1:
            first = a
        else:
            work['interval_remainders'] += 1
            first = a+(residue-a)%stride
        if first > b:
            work['empty_progressions'] += 1
        for x in range(first, b+1, stride):
            work['coordinate_divisibility_probes'] += 1
            work['divisibility_tests'] += 1
            y, remainder = divmod(n, x)
            if remainder == 0 and u*x+v*y == z:
                yield x


def run(n, mode, stop=False):
    solver = None if mode == 'sqrt' else CoordinateSolver(mode)
    return scan(n, 'farey_exact24', stop=stop, line_solver=solver)


def oracle_controls():
    """Compare raw congruences and exact rows on arbitrary small products and traces."""
    solver = CoordinateSolver('coordinate')
    hybrid = CoordinateSolver('hybrid')
    counts = Counter()
    for n in range(1, 20):
        for u in range(1, 6):
            for v in range(1, 6):
                if gcd(u, v) != 1:
                    continue
                for z in range(1, 22):
                    lane = solver.progression(n, u, v, z, Counter())
                    for a, b in ((1, 0), (1, 1), (1, 7), (4, 9)):
                        raw = [x for x in range(a, b+1) if (z*x-v*n)%u == 0 and (u*x-z)%v == 0]
                        actual = [] if lane is None else list(range(a+(lane[0]-a)%lane[1], b+1, lane[1]))
                        truth = [x for x in range(a, b+1) for y in range(z//v+1) if x*y == n and u*x+v*y == z]
                        coord = list(solver(n, a, b, u, v, z, Counter()))
                        hybrid_work = Counter()
                        mixed = list(hybrid(n, a, b, u, v, z, hybrid_work))
                        roots = list(solve_levels(n, a, b, (u, v, z, z), False, Counter()))
                        if actual != raw or coord != truth or mixed != truth or roots != truth:
                            raise ArithmeticError(f'Line controls disagree at {(n, u, v, z, a, b)}')
                        counts['block_lines'] += 1
                        counts['gcd_incompatible'] += int(lane is None)
                        counts['compatible_nonunit'] += int(lane is not None and gcd(z, u) > 1)
                        counts['reduced_stride_fallbacks'] += hybrid_work['hybrid_reduced_stride_fallbacks']
                        counts['shares_with_both_weights'] += int(gcd(z, u)>1 and gcd(z, v)>1)
                        counts['multiple_coordinates'] += int(len(raw)>1)
                        counts['multiple_factor_rows'] += int(len(truth)>1)
                        counts['repeated_factor_rows'] += sum(x*x == n for x in truth if x > 1)
    return counts


def measured(work):
    keys = ('tested_levels', 'discriminant_square_roots', 'root_divmods', 'divisibility_tests',
            'coordinate_sign_checks', 'coordinate_progressions', 'empty_progressions',
            'coordinate_divisibility_probes', 'hybrid_sqrt_lines', 'hybrid_reduced_stride_fallbacks', 'slope_extended_gcds',
            'slope_euclidean_divmods', 'label_extended_gcds', 'label_euclidean_divmods',
            'label_remainders', 'coordinate_remainders', 'interval_remainders', 'nonunit_labels',
            'nonunit_product_divmods', 'gcd_rejections', 'reduced_modulus_divisions')
    return {key: work[key] for key in keys if work[key] or key in ('discriminant_square_roots', 'divisibility_tests')}


def compare(products, prior):
    totals = {}
    common = {}
    for mode in METHODS:
        complete, early = Counter(), Counter()
        for n, expected in products:
            hits, work, first = run(n, mode)
            if hits != [expected] or first is None:
                raise ArithmeticError(f'{mode} returned {hits} on {n}')
            stopped, stop_work, _ = run(n, mode, stop=True)
            if stopped != [expected] or stop_work != first:
                raise ArithmeticError(f'{mode} first-hit snapshot differs from actual termination')
            complete.update(work)
            early.update(first)
        shared = {period: {key: work[key] for key in COMMON}
                  for period, work in (('complete', complete), ('to_first', early))}
        if mode == 'sqrt':
            common = shared
            for period, work in (('complete', complete), ('to_first', early)):
                if any(work[key] != prior[period].get(key, 0)
                       for key in (*COMMON, 'discriminant_square_roots', 'divisibility_tests')):
                    raise ArithmeticError('Baseline disagrees with the frozen exact-modulo-24 Farey run')
        elif shared != common:
            raise ArithmeticError('A replacement solver changed the public strip or label schedule')
        totals[mode] = {'complete': measured(complete), 'to_first': measured(early)}
    return dict(products=len(products), common_schedule=common, methods=totals)


def study():
    prior = json.loads(FAREY_FIXTURE.read_text())['groups']
    groups = {}
    for name, pairs in (('ratio', ratio_cohort()), ('holdout', holdout_cohort())):
        products = [(p*q, p) for p, q in pairs]
        if any(simple_odd(n, False) != [p] for n, p in products):
            raise ArithmeticError('Small input labels disagree with direct trial')
        groups[name] = compare(products, prior[name]['methods']['farey_exact24'])
    for name, original in public_controls().items():
        n, p = int(original['n']), int(original['factors'][0])
        groups[name] = dict(product=original['n'], expected_factors=original['factors'],
                            **compare([(n, p)], prior[name]['methods']['farey_exact24']))
    return dict(inputs='Original 99 prescribed-ratio and 64 holdout inputs, then 41/46-bit products read from modular-hyperbola.json. Only N reaches each scan.',
                scan='Ascending fixed-width Farey strips, exact modulus-24 labels, common nonnegative discriminant requirement. Full runs and actual first-hit termination agree with the snapshots. All local solvers retain the original factor-product and trace checks.',
                solvers='sqrt uses the existing quadratic routine. coordinate solves the two linear congruences on every nonnegative label, including gcd reduction. hybrid uses the quadratic when uv is too small, then rejects gcd incompatibility and uses the quadratic if the reduced stride is still smaller than the block population.',
                work='Each Euclidean quotient/remainder pair counts once. Slope coefficients occupy one reusable cache entry. Separate remainder counters cover argument reduction, CRT and interval alignment. Divisibility tests include singleton strips, roots and coordinate trials. Gcd information is used only to accept or reject this line; it never ends the search by returning a divisor from another line. Counters have different costs.',
                oracle=oracle_controls(), groups=groups)


def timings():
    print(platform.python_implementation(), platform.python_version(), platform.platform())
    for name, row in public_controls().items():
        n, expected = int(row['n']), int(row['factors'][0])
        for stop in (False, True):
            samples = {mode: [] for mode in METHODS}
            for repeat in range(6):
                order = METHODS[repeat%3:]+METHODS[:repeat%3]
                for mode in order:
                    start = process_time_ns()
                    hits, _, _ = run(n, mode, stop)
                    elapsed = process_time_ns()-start
                    if hits != [expected]:
                        raise ArithmeticError('Timing returned incorrect factors')
                    if repeat:
                        samples[mode].append(elapsed)
            print(name, 'first' if stop else 'complete', 'median CPU ms',
                  {mode: round(median(values)/1e6, 3) for mode, values in samples.items()})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timings', action='store_true', help='time both larger inputs with counters enabled')
    if parser.parse_args().timings:
        timings()
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Coordinate-solver results differ from the reviewed fixture')
    print('Verified coordinate recovery, local line controls and all 165 complete/first-hit comparisons.')
