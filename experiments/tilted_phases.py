"""Price short progressions with exact fourth- and sixth-root masks."""
from math import gcd, log2, prod
from pathlib import Path
import re

from experiments.tilted_orientation import control
from experiments.tilted_radix import certificate as previous
from experiments.tilted_swap import OMIT, bounds, schedule
from experiments.tilted_trace_schedule import budget
from experiments.tilted_trace_sieve_counts import forecast, up


def certificate():
    data, _ = bounds()
    tails = previous()[2]['tails']
    extra = forecast(endpoint=311, first=19, omit=OMIT, slices=30, smooth=15,
                     primitive=True, hexagon=True, clip=True, unordered=True,
                     prefixes=8, tight=True, families=True, phases=True)
    assert all(data[k] == extra[k] for k in ('m', 'H', 'selected', 'period'))
    combined = [min(upper, extra['tails'][j]) for j, upper in enumerate(tails)]
    return schedule(data, combined)


def example():
    n = 2605803132100061
    factors, work, hits = control(n, P=2**26, hexagon=True, reflect=True)
    assert factors == [50500001, 51600061]
    assert hits == [(57, 87, 6805636164, [321], 0, 0, 158, 50500001)]
    a, t = hits[0][:2]
    g = gcd(a, 6)
    assert gcd(a, 385) == 1 and g == 3 and (a+t*n) % 12 == 0
    assert (a+t*n)//6 % 6 == 4 and gcd((a+t*n)//12, g) == 1
    return factors, work, hits


def check_twists():
    """Evaluate the smoothed Jacobi sums directly in integer coordinates."""
    count = 0
    fourth = ((1, 0), (0, 1), (-1, 0), (0, -1))
    sixth = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    for primes in ((5,), (7,), (5, 7), (7, 11)):
        d = prod(primes)
        signs = [prod({0: 0, 1: 1}.get(pow(x, (p-1)//2, p), -1) for p in primes)
                 for x in range(d)]
        for h in (3, 15):
            for U in (0, 1, d-1, d+1, 2*d+3, h*d+1):
                J = max(1, up(U, h))
                A = U+J-1
                for step in (6, 12):
                    # Group indices by their sum. Each has this multiplicity
                    # in the product of two intervals of lengths A and J.
                    terms = [min(i+1, A, J, A+J-1-i)*signs[(-17+step*(i-J+1)) % d]
                             for i in range(A+J-1)]
                    for roots, freqs in ((fourth, (1, 3)), (sixth, range(1, 6))):
                        for t in freqs:
                            values = [roots[(t*i-7) % len(roots)] for i in range(len(terms))]
                            a = sum(c*z[0] for c, z in zip(terms, values))
                            b = sum(c*z[1] for c, z in zip(terms, values))
                            if len(roots) == 4:
                                assert a*a+b*b <= d*A*J
                            else:
                                rate = 6 if t in (1, 5) else 4
                                assert a*a+3*b*b <= rate*d*(h+1)*J*J
                            count += 1
    return count


def verify():
    groups, total, report = certificate()
    _, prior, before = previous()
    old = budget()['old_records']
    assert report['records'] <= total and 152*total < 10*old
    assert 1000*total < 965*prior
    assert report['periods'] == before['periods'] == 2248560
    assert [i for i, t in enumerate(report['tails']) if t < before['tails'][i]] == list(range(4, 13))
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedPhases.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert groups == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    print('reference / rounded budget', old/total, 'prior saving %', 100*(1-total/prior))
    for part in ('babies', 'giants', 'records'):
        print(part, report[part], 'log2', log2(report[part]))
    print('rounded', total, 'log2', log2(total))
    print('twisted boxes', check_twists())
    print('toy', *example())


if __name__ == '__main__':
    verify()
