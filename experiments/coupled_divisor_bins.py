"""Search for one or two divisor-sum bins using only the product; replay their measurements."""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path

from experiments import divisor_alias_interval as fourier
from experiments import divisor_grid_census as grid


RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "coupled-divisor-bins.json"
PRODUCTS = (35, 221, 323)


def wheel(degree, work):
    core, gain = degree, 1
    for prime in (2, 3):
        power = geometric = 1
        while True:
            work['wheel_divmods'] += 1
            quotient, remainder = divmod(core, prime)
            if remainder:
                break
            core = quotient
            power *= prime
            geometric += power
        gain *= geometric
    return core, gain


def is_prime(value, work):
    """Return only the prime/composite decision, without retaining any trial divisor."""
    work['primality_sqrts'] += 1
    for d in range(2, isqrt(value) + 1):
        work['primality_remainders'] += 1
        if value % d == 0:
            return False
    return value > 1


def prepare(n):
    if n <= 1 or gcd(n, 6) != 1:
        raise ValueError('Expected a product coprime to 6')
    work = Counter()
    # All multiples of n up through 4*n reduce to n, since n is coprime to 6.
    # Other residuals may share a prime with n. Never compare them or their trial
    # divisors with n, and never query primality or a divisor sum for core n.
    known = {1: 1, n: None}
    terms = []
    for degree in range(2, 4*n + 1):
        core, gain = wheel(degree, work)
        if core not in known:
            known[core] = core + 1 if is_prime(core, work) else None
        sigma = known[core]
        constant = -degree - 1
        if sigma is not None:
            constant += gain*sigma
        terms.append((degree, constant, core if sigma is None else None, gain))
    work['degrees_prepared'] = len(terms)
    return terms, dict(work)


@dataclass
class GridChoice:
    period: int
    residues: tuple
    weights: tuple
    gain: int
    intercept: int

    @property
    def norm(self):
        return sum(abs(w) for w in self.weights)

    @property
    def amplification(self):
        return Fraction(self.norm, self.gain)


def paired_choices(n, period, rows, constants, work):
    """Only compare rows with proportional nonempty off-target coefficients."""
    groups = defaultdict(list)
    loads = {}
    targets = []
    work['all_unordered_pairs'] += period * (period - 1) // 2
    for i, row in enumerate(rows):
        nuisance = sorted((core, weight) for core, weight in row.items() if core != n)
        if not nuisance:
            continue
        load = 0
        for _, weight in nuisance:
            load = gcd(load, weight)
        key = tuple((core, weight // load) for core, weight in nuisance)
        work['signature_gcds'] += len(nuisance)
        work['signature_integer_divisions'] += len(nuisance)
        work['nonempty_signatures'] += 1
        groups[key].append(i)
        loads[i] = load
        if row[n]:
            targets.append((i, key))

    for target, key in targets:
        for peer in groups[key]:
            if peer == target or (peer < target and rows[peer][n]):
                continue
            work['matching_pairs_examined'] += 1
            i, j = sorted((target, peer))
            common = gcd(loads[i], loads[j])
            u, v = loads[j] // common, -(loads[i] // common)
            gain = u * rows[i][n] + v * rows[j][n]
            if not gain:
                continue
            if gain < 0:
                u, v, gain = -u, -v, -gain
            base = u * constants[i] + v * constants[j] + gain * (n + 1)
            yield GridChoice(period, (i, j), (u, v), gain, base)


def grid_rows(terms, m, work):
    constants = [0]*m
    rows = [Counter() for _ in range(m)]
    work['bins_built'] += m
    for degree, constant, core, gain in terms:
        r = degree % m
        constants[r] += constant
        if core is not None:
            rows[r][core] += gain
            work['symbolic_coefficient_additions'] += 1
    work['degree_mod_classifications'] += len(terms)
    return rows, constants


def search(n, terms, paired, limit):
    """First period, then least error amplification, then lexicographic residue order."""
    work = Counter()
    for m in range(1, limit + 1):
        work['periods'] += 1
        rows, constants = grid_rows(terms, m, work)
        choices = []
        if paired:
            choices.extend(paired_choices(n, m, rows, constants, work))
        else:
            for i, row in enumerate(rows):
                work['single_bins_considered'] += 1
                if row[n] and len(row) == 1:
                    choices.append(GridChoice(m, (i,), (1,), row[n], constants[i]+row[n]*(n+1)))
        if choices:
            work['solutions_at_first_period'] = len(choices)
            chosen = min(choices, key=lambda c: (c.amplification, c.residues))
            equations = [dict(residue=i, constant=constants[i],
                              sigma={str(t): w for t, w in sorted(rows[i].items())})
                         for i in chosen.residues]
            return chosen, equations, dict(work)
    return None, [], dict(work)


def certify(n, choice):
    """Check just the selected progressions afresh. Combine like cores before primality tests."""
    work = Counter()
    coefficients = Counter()
    constant = 0
    for residue, weight in zip(choice.residues, choice.weights):
        for degree in range(2+(residue-2) % choice.period, 4*n + 1, choice.period):
            core, gain = wheel(degree, work)
            coefficients[core] += weight*gain
            constant -= weight*(degree+1)
            work['indexed_degrees'] += 1
    gain = coefficients.pop(n, 0)
    constant += coefficients.pop(1, 0) + gain*(n+1)
    canceled = sorted(t for t, w in coefficients.items() if w == 0)
    tested = sorted(t for t, w in coefficients.items() if w != 0)
    for t in tested:
        if not is_prime(t, work):
            raise ArithmeticError('Uncanceled composite off-target')
        constant += coefficients[t]*(t+1)
    if (gain, constant) != (choice.gain, choice.intercept):
        raise ArithmeticError('Certificate disagrees with selected gain or intercept')
    return dict(canceled_without_query=canceled, verified_prime_cores=tested, work=dict(work))


def histogram(n, m):
    """Compute the observation polynomial from ordered pairs, including any with product n."""
    bins = [0]*m
    terms = 0
    for a in range(2, 2*n + 1):
        upper = 4*n//a
        for b in range(2, upper + 1):
            bins[(a*b) % m] += a
        terms += upper-1
    return bins, dict(row_divisions=2*n-1, ordered_product_residues_and_additions=terms,
                      occupied_bins=sum(bool(w) for w in bins), coefficient_mass=sum(bins))


def cosine_table(period):
    values = [fourier.cosine_entry(k, period) for k in range(period//2+1)]

    def lookup(k):
        k %= period
        return values[min(k, period-k)]

    return lookup


def read_sum(n, choice, readings, error, require_split=True):
    mean = fourier.mirrored_mean(choice.period, readings)
    center = (choice.norm*mean-choice.intercept)/choice.gain
    radius = choice.amplification*error
    first, last = fourier.even_bounds(center, radius)
    split = fourier.split_from_sum(n, first) if first == last else None
    if split is None and require_split:
        raise ArithmeticError('Rounded samples did not certify a unique split')
    return dict(sum_center=str(center), sum_radius=str(radius), even_interval=[first, last],
                uniform_reading_error=str(error), factors=[str(p) for p in split] if split else None)


def projected_readings(n, choice, bins, require_split=True):
    m, half = choice.period, choice.period//2 + 1
    # Move each phase into the real-coefficient polynomial before sampling it.
    shifted = Counter()
    occupied = [(t, w) for t, w in enumerate(bins) if w]
    for residue, weight in zip(choice.residues, choice.weights):
        for t, w in occupied:
            shifted[(t-residue) % m] += weight*w
    terms = [(t, w) for t, w in shifted.items() if w]
    cosine = cosine_table(m)
    centers = [Fraction(sum(w*cosine(j*t) for t, w in terms), fourier.SCALE*choice.norm)
               for j in range(half)]
    table_error = Fraction(sum(abs(w) for _, w in terms), choice.norm)*fourier.COSINE_ERROR
    samples, error = fourier.quantize(centers, table_error, 1)
    work = dict(real_readings=half, rounding_operations=half, rational_horner_steps=12*half,
                shifted_bin_weighted_additions=len(choice.weights)*len(occupied),
                cosine_weighted_additions=len(terms)*half)
    return dict(result=read_sum(n, choice, samples, error, require_split), work=work)


def raw_readings(n, choice, bins, require_split=True):
    """Quantize the complex field first, then apply an approximate phase to the rounded data."""
    m, half = choice.period, choice.period//2 + 1
    fine = lcm(m, 4)  # sin(x) = cos(pi/2-x), also for odd periods.
    cosine = cosine_table(fine)
    step = fine//m
    occupied = [(t, w) for t, w in enumerate(bins) if w]
    work = Counter()
    projected = []
    component_rounding = max_l1 = Fraction(0)
    for j in range(half):
        real = Fraction(sum(w*cosine(step*j*t) for t, w in occupied), fourier.SCALE)
        work['raw_real_readings'] += 1
        work['field_weighted_additions'] += len(occupied)
        # Conjugation makes the imaginary component exactly zero at either real root.
        imag = Fraction(0)
        y = 0
        if (2*j) % m:
            imag = Fraction(sum(w*cosine(fine//4-step*j*t) for t, w in occupied), fourier.SCALE)
            y = round(imag)
            work['raw_imaginary_readings'] += 1
            work['field_weighted_additions'] += len(occupied)
        x = round(real)
        component_rounding = max(component_rounding, abs(x-real), abs(y-imag))
        max_l1 = max(max_l1, abs(x)+abs(y))
        phase_real = sum(w*cosine(step*j*r) for r, w in zip(choice.residues, choice.weights))
        phase_sine = sum(w*cosine(fine//4-step*j*r) for r, w in zip(choice.residues, choice.weights))
        work['phase_weighted_additions'] += 2*len(choice.weights)
        projected.append(Fraction(phase_real*x+phase_sine*y, fourier.SCALE*choice.norm))
    component_error = component_rounding + sum(bins)*fourier.COSINE_ERROR
    # The exact normalized phase has modulus at most one. 99/70 > sqrt(2).
    # Apply the phase-table error to the rounded field components separately.
    phase_error = max_l1*fourier.COSINE_ERROR
    error = Fraction(99, 70)*component_error + phase_error
    work['rational_horner_steps'] = 12*(fine//2+1)
    work['complex_to_real_dots'] = half
    return dict(result=read_sum(n, choice, projected, error, require_split), component_error=str(component_error),
                phase_application_error=str(phase_error), work=dict(work))


def replay(n, terms, paired):
    choice, equations, discovery = search(n, terms, paired, 4*n + 1)
    if choice is None:
        raise ArithmeticError('No eligible grid in the fixed search budget')
    certificate = certify(n, choice)
    bins, setup = histogram(n, choice.period)
    measured = projected_readings(n, choice, bins)
    # Independent mean-only comparator groups unordered factor pairs into progressions.
    exact, direct_work = [], []
    for r in choice.residues:
        value, work = grid.direct_zero_bin(n, choice.period, -r)
        if value != bins[r]:
            raise ArithmeticError('Direct bin and ordered-pair histogram disagree')
        exact.append(value)
        direct_work.append(work)
    recovered = measured['result']['even_interval'][0]
    if sum(w*a for w, a in zip(choice.weights, exact)) != choice.intercept + choice.gain*recovered:
        raise ArithmeticError('Exact bin identity disagrees with bounded replay')
    row = dict(period=choice.period, equations=equations, weights=list(choice.weights), gain=choice.gain,
               intercept=choice.intercept, error_amplification=str(choice.amplification),
               discovery_work=discovery, certificate=certificate, histogram_setup=setup,
               normalized_projection=measured, exact_bins=exact, direct_exact_bin_work=direct_work)
    if paired:
        row['raw_complex'] = raw_readings(n, choice, bins)
        m = choice.period
        half = m//2+1
        difference = choice.residues[0]-choice.residues[1]
        # Two phase readings coincide up to sign at j when their ratio is real.
        aligned = sum(2*j*difference % m == 0 for j in range(half))
        row['separate_phase_readings'] = dict(two_per_node=2*half, endpoint_reuse_only=m,
                                              all_collinear_phase_reuse=2*half-aligned)
    return row


def control(n):
    terms, setup = prepare(n)
    single = replay(n, terms, False)
    coupled = replay(n, terms, True)
    # Baseline runs only after all selections and observations. Use the same gcd(n,6)=1 promise.
    trials = 0
    for d in range(5, isqrt(n) + 1, 2):
        if d % 3:
            trials += 1
            if n % d == 0:
                break
    else:
        raise ArithmeticError('Expected distinct prime factors above three')
    split = [str(d), str(n//d)]
    for observation in (single['normalized_projection'], coupled['normalized_projection'], coupled['raw_complex']):
        if observation['result']['factors'] != split:
            raise ArithmeticError('Independent trial split disagrees with measurement')
    primality = Counter()
    if not all(is_prime(int(p), primality) for p in split):
        raise ArithmeticError('Recovered factors were not both prime')
    return dict(n=str(n), shared_discovery_setup=setup, single=single, coupled=coupled,
                post_replay_trial=dict(factors=split, product_remainders=trials, primality=dict(primality)))


def study():
    return dict(control_selection='221 and 323 are previously explored positive examples. '
                '35 is a previously explored control where the first coupled period is longer.',
                selection_model='Assume n is a product of distinct primes above 3. Through degree 4n, '
                'strip powers of 2 and 3. Treat core n and every remaining composite core as separate '
                'formal divisor sums. Off-target trial divisions return only a primality flag. '
                'A genuine pair must cancel a nonempty nuisance support and retain positive target gain. '
                'Minimize period, then normalized error amplification, then residues.',
                observation_model='Each normalized reading directly measures the chosen real linear '
                'projection at a conjugate-pair representative. Raw complex acquisition instead '
                'rounds each independent real and imaginary component before combining. The digital '
                'simulation explicitly visits every ordered product through 4n, including n.',
                pi_certificate=fourier.verify_pi(), controls=[control(n) for n in PRODUCTS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare with the checked-in receipt')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Coupled divisor-bin receipt differs from replay')
        print('Verified single and coupled grid minima, rational observations, and trial splits for 35, 221, 323.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
