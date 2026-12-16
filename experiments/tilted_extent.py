"""Search a shorter interval using the public shortfall P^2 - N."""
from math import log2, prod
from pathlib import Path
import re

from experiments.tilted_hexagon import extent, parameters
from experiments.tilted_orientation import control
from experiments.tilted_lifted import certificate as uniform
from experiments.tilted_phases import certificate as reference
from experiments.tilted_swap import schedule
from experiments.tilted_trace_sieve_counts import forecast


P = 2**1024
# Each pair gives a minimum product (1-1/(2*k))*P^2 and the second
# omitted prime. The choice uses only a comparison on the public N.
BANDS = ((2, 59), (4, 83), (8, 127), (16, 163), (32, 233), (64, 307))


def choose(n, cap=P):
    if cap < 1 or not cap*cap <= 2*n < 2*cap*cap:
        raise ValueError('require a product in the upper half of the size range')
    return next(((k, r) for k, r in reversed(BANDS) if 2*k*(cap*cap-n) <= cap*cap), (1, 41))


def certificate(k, r):
    # Recompute the entire tail estimate for this geometry and modulus.
    data = forecast(endpoint=311, first=19, omit=(17, r), slices=18*k, smooth=15,
                    primitive=True, hexagon=True, clip=True, unordered=True,
                    tight=True, families=True, phases=True, stretch=k)
    R, L, H = extent(data['m'], P, P*P-P*P//(2*k), k)
    assert H == data['H'] and 24*R < data['m']
    groups, total, rep = schedule(data, list(data['tails'].values()))
    rep.update(radius=R, modulus=data['m'], stride=L, H=H,
               divisions=((1+64*k*k)*(6*data['m'])**2).bit_length()+1)
    return groups, total, rep


def example():
    n, cap, primes = 4032004321001147, 2**26, (17, 11)
    assert choose(n, cap)[0] == 4
    results = []
    m = prod(primes)
    for k in (None, 1, 4):
        geo = parameters(m, cap) if k is None else extent(m, cap, n, k)
        factors, work, hits = control(n, cap, primes, primes, hexagon=True, reflect=True, stretch=k)
        assert factors == [63000037, 64000031]
        results.append((geo, work, hits))
    assert results[-1][2] == [(187, 187, 23696978844, [111, 128], 2, 0, 62, n)]
    return results


def grid():
    """Compare public rules on 64 products spanning the allowed size range."""
    from collections import Counter
    from math import isqrt
    from experiments.sieve_forecast import primes_through
    cap, primes = 2**26, (17, 11)
    small = primes_through(isqrt(cap))

    def sample(start, count):
        found = []
        for v in range(start+1, cap, 2):
            if all(v % p for p in small):
                found.append(v)
            if len(found) == count:
                return found
        raise AssertionError('sample ran beyond the prime cap')

    totals, outcomes, scales = [Counter() for _ in range(3)], Counter(), Counter()
    for start in (48000000, 51000000, 56000000, 59000000, 61000000, 63000000, 65000000, 66800000):
        p, = sample(start, 1)
        for q in sample(start+100000, 8):
            n = p*q
            k, _ = choose(n, cap)
            scales[k] += 1
            checks = []
            for scale in (None, 1, k):
                try:
                    fs, work, _ = control(n, cap, primes, primes, hexagon=True,
                                          reflect=True, stretch=scale)
                except ValueError as exc:
                    if 'order check' not in str(exc):
                        raise
                    checks.append(None)
                else:
                    assert fs == [p, q]
                    checks.append(work)
            outcomes[tuple(w is not None for w in checks)] += 1
            if all(checks):
                for tally, work in zip(totals, checks):
                    tally.update(work)
                outcomes['more pairs'] += checks[2]['pairs'] > checks[0]['pairs']
                outcomes['more vs fixed weights'] += checks[2]['pairs'] > checks[1]['pairs']
    return outcomes, scales, totals


def verify():
    baseline = uniform()[0]
    assert baseline < reference()[1]
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedExtentPrice.lean').read_text()
    for k, r in BANDS:
        groups, total, rep = certificate(k, r)
        assert rep['records'] <= total < baseline
        table = source.split(f'-- BEGIN {k}\n')[1].split('-- END')[0]
        rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
        assert groups == [tuple(map(int, row)) for row in rows]
        fields = (k, r, rep['radius'], rep['H'], rep['periods'], total)
        assert 'check ' + ' '.join(map(str, fields)) + f' plan{k} = true' in source
        print('stretch', k, 'omitted', r, 'rows log2', log2(rep['tails'][0]),
              'total log2', log2(total), 'saving %', 100*(1-total/baseline))
    for geo, work, hits in example():
        print('small replay', geo, work, hits)
    print('grid', *grid())


if __name__ == '__main__':
    verify()
