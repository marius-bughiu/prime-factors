"""Minimum additive Fourier periods and rounded readings for bounded classroom products."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, gcd, isqrt
from pathlib import Path
from statistics import median

from experiments import divisor_alias_interval as fourier


RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "divisor-grid-census.json"
WIDTHS = range(4, 9)
PRODUCTS = (35, 77, 91)  # First three balanced products of distinct primes above three.
MODELS = ("prime", "smooth23")


def status_tables(limit):
    """Shared finite setup. A status says only whether an off-target qualifies."""
    prime = bytearray([1])*(limit+1)
    prime[:2] = bytes(2)
    marks = 0
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            writes = 1+(limit-p*p)//p
            prime[p*p::p] = bytes(writes)
            marks += writes
    smooth = bytearray(prime)
    smooth[1] = 1
    copies = 0
    for v in range(2, limit+1):
        if v % 2 == 0:
            smooth[v] = smooth[v//2]
            copies += 1
        elif v % 3 == 0:
            smooth[v] = smooth[v//3]
            copies += 1
    work = dict(status_entries_per_table=limit+1, sieve_marks=marks,
                wheel_status_rows=limit-1, wheel_divisions=copies,
                wheel_remainders=(limit-1)+(limit-1)//2)
    return dict(prime=prime, smooth23=smooth), work


def reference_tables(limit):
    """Verifier only: trial primes, then generate each allowed smooth multiple."""
    primes = []
    prime = bytearray(limit+1)
    for v in range(2, limit+1):
        is_prime = True
        for p in primes:
            if p*p > v:
                break
            if v % p == 0:
                is_prime = False
                break
        if is_prime:
            primes.append(v)
            prime[v] = 1
    smooth = bytearray(limit+1)
    for t in [1]+[p for p in primes if p>3]:
        a = t
        while a <= limit:
            b = a
            while b <= limit:
                smooth[b] = 1
                b *= 3
            a *= 2
    return dict(prime=prime, smooth23=smooth)


def periods(n, model, prime, work):
    # The next l forward shifts include a multiple of l if l does not
    # divide M. For the smooth model, l² forward shifts force l² for l>3.
    primorial = 1
    maximum = 3*n+1
    bands = []
    for p in range(2, n+1):
        if not prime[p] or (model == "smooth23" and p <= 3):
            continue
        limit = p if model == "prime" else p*p
        upper = 3*n//limit
        bands.append((upper+1, maximum, primorial))
        maximum = upper
        primorial *= p
        work["primorial_steps"] += 1
        if primorial > 3*n+1 or maximum == 0:
            break
    else:
        bands.append((1, maximum, primorial))
    for lo, hi, step in reversed(bands):
        work["bands_entered"] += 1
        yield from range(((lo+step-1)//step)*step, hi+1, step)


def min_period(n, model, tables):
    """Find the least period; the exponent n itself is skipped."""
    status = tables[model]
    work = Counter(periods=0, status_lookups=0)
    for m in periods(n, model, tables["prime"], work):
        work["periods"] += 1
        probes = 0
        for v in range(2+(n-2)%m, 4*n+1, m):
            if v == n:
                continue
            probes += 1
            if not status[v]:
                break
        else:
            work["status_lookups"] += probes
            return m, work
        work["status_lookups"] += probes
    raise ArithmeticError("A period above 3n must isolate the target")


def reference_min(n, status):
    # Every positive period is visited, with the two sides of the target read separately.
    for m in range(1, 3*n+2):
        if 0 not in status[n+m:4*n+1:m] and 0 not in status[2+(n-2)%m:n:m]:
            return m
    raise ArithmeticError("No reference minimum")


def certify(n, m, model):
    """Independently certify each off-target coefficient at this period by trial."""
    total = 0
    work = Counter(off_targets=0, wheel_divmods=0, primality_sqrts=0, primality_remainders=0)
    for v in range(2+(n-2)%m, 4*n+1, m):
        if v == n:
            continue
        work["off_targets"] += 1
        rest, sigma = v, 1
        for p in ((2, 3) if model == "smooth23" else ()):
            power_sum = power = 1
            while True:
                work["wheel_divmods"] += 1
                quotient, remainder = divmod(rest, p)
                if remainder:
                    break
                rest = quotient
                power *= p
                power_sum += power
            sigma *= power_sum
        if rest > 1:
            work["primality_sqrts"] += 1
            for d in range(2, isqrt(rest)+1):
                work["primality_remainders"] += 1
                if rest % d == 0:
                    raise ArithmeticError("An off-target residual was composite")
            sigma *= rest+1
        total += sigma-v-1
    return total, work


def reference_correction(n, m):
    """Verifier only: sum actual proper divisors of every off-target by pairing."""
    total = 0
    for j in range(-((n-2)//m), 3*n//m+1):
        if j == 0:
            continue
        v = n+j*m
        for d in range(2, isqrt(v)+1):
            q, rem = divmod(v, d)
            if rem == 0:
                total += d if d == q else d+q
    return total


def progression_weight(a, b, stride, count):
    """Sum (a+b+t*stride) over count consecutive off-diagonal pairs."""
    return count*(a+b)+stride*(count*(count-1)//2)


def direct_zero_bin(n, m, shift):
    """Exact mean alone: solve a*b+shift ≡ 0 mod m at most once per row."""
    total = 0
    rows = isqrt(4*n)-1
    inversions = groups = diagonal_hits = 0
    for a in range(2, rows+2):
        if (a*a+shift) % m == 0:
            total += a
            diagonal_hits += 1
        g = gcd(a, m)
        if shift % g:
            continue
        stride = m//g
        first = a+1
        if stride > 1:
            representative = (-(shift//g)*pow(a//g, -1, stride)) % stride
            first += (representative-first) % stride
            inversions += 1
        last = 4*n//a
        if first <= last:
            total += progression_weight(a, first, stride, 1+(last-first)//stride)
            groups += 1
    return total, dict(row_gcds=rows, modular_inverses=inversions,
                       diagonal_hits=diagonal_hits, progression_groups=groups)


def folded_centers(n, m, shift):
    """Group a<b and its reverse, then aggregate cosine weights in equal residues."""
    degree = 4*n
    bins = [0]*m
    rows = isqrt(degree)-1
    groups = repeated = 0
    for a in range(2, rows+2):
        last = degree//a
        stride = m//gcd(a, m)
        bins[(a*a+shift)%m] += a
        for b in range(a+1, min(a+stride, last)+1):
            count = 1+(last-b)//stride
            weight = progression_weight(a, b, stride, count)
            bins[(a*b+shift)%m] += weight
            groups += 1
            repeated += count > 1
    half = m//2+1
    reflected = [0]*half
    for s, value in enumerate(bins):
        reflected[min(s, m-s)] += value
    occupied = [(s, v) for s, v in enumerate(reflected) if v]
    table = [fourier.cosine_entry(i, m) for i in range(half)]
    centers = []
    multiplications = 0
    for j in range(half):
        weights = [0]*half
        for s, v in occupied:
            k = (j*s)%m
            weights[min(k, m-k)] += v
        total = 0
        for value, cosine in zip(weights, table):
            if value:
                total += value*cosine
                multiplications += 1
        centers.append(Fraction(total, fourier.SCALE))
    work = dict(diagonal_rows=rows, row_gcds=rows, row_bound_and_stride_divisions=2*rows,
                progression_groups=groups, groups_with_multiple_terms=repeated,
                reflection_additions=m, frequency_additions=half*len(occupied),
                cosine_products=multiplications, rational_horner_steps=12*half, real_readings=half)
    return centers, sum(bins)*fourier.COSINE_ERROR, bins[0], work


def control(n, tables, ref):
    rows = []
    for model in ("four_aliases",)+MODELS:
        discovery, certificate = {}, {}
        if model == "four_aliases":
            m, correction, gain = n, 5*n+11, 15
        else:
            m, discovery = min_period(n, model, tables)
            if m != reference_min(n, ref[model]):
                raise ArithmeticError("Control minimum differs from complete scan")
            correction, certificate = certify(n, m, model)
            if correction != reference_correction(n, m):
                raise ArithmeticError("Control correction differs from enumerated divisors")
            gain = 1
        shift = (-n)%m
        centers, error, exact_bin, fold_work = folded_centers(n, m, shift)
        direct, direct_error, direct_work = fourier.grid_centers(n, m, shift)
        exact, exact_work = direct_zero_bin(n, m, shift)
        if centers != direct or error != direct_error or exact != exact_bin:
            raise ArithmeticError("Folded and ordered-pair evaluations disagree")
        quantum, budget = (20, 14) if gain == 15 else (1, Fraction(3, 4))
        samples, max_error = fourier.quantize(centers, error, quantum)
        mean = fourier.mirrored_mean(m, samples)
        center = (mean-correction)/gain
        low, high = fourier.even_bounds(center, Fraction(budget, gain))
        factors = fourier.split_from_sum(n, low) if low == high else None
        if max_error > budget or factors is None or exact_bin != gain*low+correction:
            raise ArithmeticError("Rounded observations did not certify the product")
        rows.append(dict(model=model, period=m, phase=shift, intercept=correction, gain=gain,
                         exact_zero_bin=exact_bin, rounding_multiple=quantum,
                         certified_sum_radius=str(Fraction(budget, gain)), sum_center=str(center),
                         sample_error_upper_milli=ceil(1000*max_error), proposed_sum=low,
                         factors=[str(v) for v in factors], discovery=dict(discovery),
                         off_target_certificate=dict(certificate), folded_work=fold_work,
                         direct_weighted_additions=direct_work["weighted_additions"],
                         exact_mean_work=exact_work))
    trial = next((p for p in range(2, isqrt(n)+1) if n % p == 0), None)
    if trial is None or not ref["prime"][trial] or not ref["prime"][n//trial]:
        raise ArithmeticError("The independent split did not certify prime factors")
    expected = [str(trial), str(n//trial)]
    if any(row["factors"] != expected for row in rows):
        raise ArithmeticError("A proposed split differs from independent trial")
    return dict(n=str(n), expected_factors=expected, rows=rows)


def direct_factor(n, bits):
    upper = 2**bits-1
    lower = max(2**(bits-1), (n+upper-1)//upper, isqrt((n-1)//2)+1)
    tests = 0
    for d in range(lower+(1-lower%2), isqrt(n)+1, 2):
        tests += 1
        if n%d == 0:
            return (d, n//d), tests
    raise ArithmeticError("No split in the public factor interval")


def width_census(bits):
    high = 2**bits
    tables, setup = status_tables(4*(high-1)**2)
    ref = reference_tables(4*(high-1)**2)
    if tables != ref:
        raise ArithmeticError("Independent residual classes disagree")
    primes = [p for p in range(high//2, high) if tables["prime"][p]]
    products = [(p, q) for p, q in combinations(primes, 2) if p*q >= high**2//2]
    trials = 0
    for p, q in products:
        split, tests = direct_factor(p*q, bits)
        if split != (p, q):
            raise ArithmeticError("Direct trial returned incorrect evaluation factors")
        trials += tests
    results = []
    periods_by_model = []
    for model in MODELS:
        ratios, lengths = [], []
        search, proofs = Counter(), Counter()
        nonzero = 0
        for p, q in products:
            n = p*q
            m, work = min_period(n, model, tables)
            if m != reference_min(n, ref[model]):
                raise ArithmeticError("Scheduled and exhaustive searches disagree")
            correction, cert_work = certify(n, m, model)
            if correction != reference_correction(n, m):
                raise ArithmeticError("Correction differs from enumerated proper divisors")
            nonzero += correction != 0
            ratios.append(Fraction(m, n))
            lengths.append(m)
            search.update(work)
            proofs.update(cert_work)
        results.append(dict(model=model, min_ratio=str(min(ratios)), median_ratio=str(median(ratios)),
                            max_ratio=str(max(ratios)), periods_below_product=sum(r<1 for r in ratios),
                            nonzero_corrections=nonzero, potential_half_readings=sum(m//2+1 for m in lengths),
                            discovery=dict(search), off_target_certificates=dict(proofs)))
        periods_by_model.append(lengths)
    return dict(prime_bits=bits, eligible_pairs=len(products), shared_setup=setup,
                direct_trial_remainders=trials, direct_trial_square_roots=2*len(products),
                direct_trial_bound_divisions=2*len(products), direct_trial_factor_quotients=len(products),
                strictly_shorter=sum(b<a for a, b in zip(*periods_by_model)), models=results)


def study():
    fourier.verify_pi()
    tables, setup = status_tables(4*max(PRODUCTS))
    reference = reference_tables(4*max(PRODUCTS))
    return dict(controls=[control(n, tables, reference) for n in PRODUCTS], control_setup=setup,
                census=[width_census(bits) for bits in WIDTHS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="replay and compare all results with the saved receipt")
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit("Grid census differs from the saved receipt")
        print("Verified the 211-product minimum-grid census and nine folded-reading controls.")
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
