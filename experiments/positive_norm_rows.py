"""Generate sign-matched sums from a small prime and an unfactored cofactor.

Run from the repository root. JSON output contains deterministic operation
counts. Add --timings for local CPU seconds, including the anchor search.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import gcd, isqrt
from pathlib import Path
from time import process_time

from experiments.reciprocal_anchor import convergent_mod, jacobi, sum_bounds
from experiments.pell_pairs import convergents
from scripts.factor import primes_through


WHEEL = 60
SMALL = tuple(p for p in primes_through(251) if p != 2)


def anchor(n, steps):
    """Choose the smallest positive period exposing a usable 3 mod 4 prime."""
    best = None
    work = Counter(steps=steps)
    for i, norm, sign, numerator, _ in convergents(n, 4, steps):
        if sign != 1 or norm % 4 != 1:
            continue
        work['odd_positive_norms'] += 1
        shared = gcd(norm, n)
        if 1 < shared < n:
            raise ValueError(f"setup already split this input at step {i}")
        d, c, prime = norm, 1, None
        for p in SMALL:
            while d % (p*p) == 0:
                d //= p*p
                c *= p
                work['square_removals'] += 1
            if prime is None and p % 4 == 3:
                work['prime_tests'] += 1
                if d % p == 0:
                    prime = p
        if d == 1 or shared != 1 or gcd(d, WHEEL) != 1:
            continue
        work['eligible_periods'] += 1
        if prime is not None:
            work['split_periods'] += 1
            if best is None or d < best[0]:
                best = (d, i, c, prime, numerator)
    if best is None:
        raise ValueError("the supplied budget found no eligible period")
    d, i, c, prime, numerator = best
    h = d//prime
    a, b = convergent_mod(4*n, i, d)
    t = numerator*pow(c, -1, n) % n
    e = a*pow(2*b, -1, d) % d
    u = (1-2*h*pow(h, -1, prime)) % d
    assert (t*t-d) % n == (e*e-n) % d == 0
    assert h % 4 == prime % 4 == 3 and gcd(h, prime) == 1
    assert u*u % d == 1 and jacobi(u, d) == -1
    work['square_divisibility_tests'] = len(SMALL)*work['odd_positive_norms'] + work['square_removals']
    work.update(replay_steps=i, removed_root=c)
    return d, prime, h, e, t, u, work


def tag(s, h, e, work, screen=False):
    """Return the common factor sign on every ordinary trace mod h."""
    work['tags'] += 1
    work['jacobi'] += 1
    first = jacobi(s-2*e, h)
    if first:
        if screen:
            work['jacobi'] += 1
            if jacobi(s+2*e, h) == -first:
                return 0
        return first
    # Both offsets can fail to be units, even on an ordinary trace.
    v = gcd(pow(s-2*e, h.bit_length(), h), h)
    work['power_gcd_splits'] += 1
    work['jacobi'] += 2
    return jacobi(s-2*e, h//v)*jacobi(s+2*e, v)


def tables(n, prime):
    """One inverse and one small symbol per nonzero residue."""
    rows = {1: set(), -1: set()}
    for x in range(1, prime):
        rows[jacobi(x, prime)].add((x+n*pow(x, -1, prime)) % prime)
    assert rows[1].isdisjoint(rows[-1])
    assert len(rows[1]) == len(rows[-1]) == (prime+1)//4
    return rows


def build(n, prime, h, e, indices, restricted, screen):
    """For each j, reuse one cofactor tag for both j and -j and all small sums."""
    rows = tables(n, prime)
    both = rows[1] | rows[-1]
    inverse = pow(h, -1, prime)
    out = []
    work = Counter(local_inversions=prime-1, local_symbols=prime-1)
    for j in indices:
        label = tag(j, h, e, work, screen) if restricted else 0
        if screen and not restricted:
            work['jacobi'] += 1
            if jacobi(j*j-4*n, h) == -1:
                continue
        if restricted and not label:
            continue
        for sign, value in ((1, j), (-1, h-j)):
            menu = rows[sign*label] if restricted else both
            for r in menu:
                out.append(value+h*((r-value)*inverse % prime))
    work['crt_residues'] = len(out)
    return out, work


def scan(n, low, high, wheel, d, residues):
    """Combine with the common wheel and visit the indicated full periods or tail."""
    inverse = pow(WHEEL, -1, d)
    period = WHEEL*d
    hits, tests = [], 0
    for r in residues:
        for w in wheel:
            start = w + WHEEL*((r-w)*inverse % d)
            first = low + (start-low) % period
            for s in range(first, high+1, period):
                tests += 1
                delta = s*s-4*n
                gap = isqrt(delta)
                if gap*gap == delta:
                    p, q = (s-gap)//2, (s+gap)//2
                    assert 1 < p < q and p*q == n
                    hits.append([str(p), str(q)])
    return dict(wheel_merges=len(wheel)*len(residues), exact_square_tests=tests,
                hits=sorted(hits))


def ordinary(n, d):
    squares = {x*x % d for x in range(d//2+1)}
    return {s for s in range(d) if (s*s-4*n) % d in squares}


def compare(n, bits, steps, timings=False):
    """The search receives no expected factors or private signs."""
    start = process_time()
    d, prime, h, e, t, u, setup = anchor(n, steps)
    lo, _, hi = sum_bounds(n, bits)
    wheel = {(x+n*pow(x, -1, WHEEL)) % WHEEL for x in range(WHEEL) if gcd(x, WHEEL) == 1}
    periods = (hi-lo+1)//(WHEEL*d)
    full = bits <= 16
    if full:
        assert d < 10000
        indices = range(1, (h+1)//2)
    else:
        assert periods >= 4 and h > 16
        indices = range(1, 9)
        hi = lo + 4*WHEEL*d-1
    result = dict(period=str(d), prime=prime, cofactor=str(h), root=str(e),
                  positive_root=str(t), involution=str(u), setup=setup,
                  full_periods=periods, wheel_classes=len(wheel), all_positions=full,
                  selected_cofactor_pairs=len(indices), scanned_complete_periods=periods if full else 4)
    if timings:
        result['setup_seconds'] = process_time()-start
    generated = {}
    for screen in (False, True):
        base, gate = ('screened', 'screened_grouped') if screen else ('local', 'grouped')
        for name, restricted in [(base, False), (gate, True)]:
            start = process_time()
            residues, work = build(n, prime, h, e, indices, restricted, screen)
            run = scan(n, lo, hi, wheel, d, residues)
            if timings:
                run['cpu_seconds'] = process_time()-start
            result[name] = dict(work=work, **run)
            generated[name] = set(residues)
            assert len(residues) == len(generated[name])
        assert generated[gate] <= generated[base]
        assert len(generated[base]) == 2*len(generated[gate])
        assert result[base]['hits'] == result[gate]['hits']
    assert generated['screened_grouped'] == generated['grouped'] & generated['screened']
    assert result['local']['hits'] == result['screened']['hits']
    if full:
        # Independent full-period checks. The large controls never build these tables.
        raw = ordinary(n, d)
        pos = {(x+n*pow(x, -1, d)) % d for x in range(1, d) if jacobi(x, d) == 1}
        assert raw <= generated['screened'] and raw & generated['grouped'] == pos
        # The bounded examples have prime h, so the extra Jacobi screen is exact.
        assert raw == generated['screened'] and pos == generated['screened_grouped']
        assert {u*s % d for s in pos} == raw-pos
        assert {s for s in raw if tag(s, d, e, Counter()) == 1} == pos
        for name, residues in [('ordinary', raw), ('positive', pos)]:
            run = scan(n, lo, hi, wheel, d, residues)
            assert run['hits'] == result['grouped']['hits']
            result[name] = dict(residues=len(residues), **run)
    return result


def collision():
    # A trace with both whole symbols zero and a repeated prime in each part.
    h, x, e = 675, 11, 1
    s = (x+pow(x, -1, h)) % h
    assert s == 502 and gcd(s+2, h) == 9 and gcd(s-2, h) == 25
    work = Counter()
    assert tag(s, h, e, work) == jacobi(x, h) == -1
    assert work['power_gcd_splits'] == 1
    for h in (3, 7, 11, 15, 27, 31, 63, 75, 91, 343, 675):
        for e in (1, 2):
            for x in range(1, h):
                if gcd(x, h) != 1:
                    continue
                s = (x+e*e*pow(x, -1, h)) % h
                assert s != 0 and tag(s, h, e, work, True) == jacobi(x, h)
                assert tag(-s, h, e, work) == -jacobi(x, h)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--timings', action='store_true')
    args = parser.parse_args()
    collision()
    cases = json.loads(Path('benchmarks/reciprocal-anchors.json').read_text())
    out = {}
    for c in cases:
        row = compare(int(c['n']), c['factor_bits'], c['steps'], args.timings)
        if c['status'] == 'complete':
            assert row['grouped']['hits'] == [c['factors']]
        else:
            assert not row['grouped']['hits']
            row['unresolved'] = c['n']
        out[c['id']] = row
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
