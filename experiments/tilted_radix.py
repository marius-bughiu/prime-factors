"""Separate primitive weights according to their gcd with six."""
from math import gcd, log2
from pathlib import Path
import re

from experiments.tilted_orientation import control
from experiments.tilted_swap import OMIT, bounds, certificate as previous, schedule
from experiments.tilted_trace_schedule import budget
from experiments.tilted_trace_sieve_counts import forecast


def certificate():
    data, tails = bounds()
    extra = forecast(endpoint=311, first=19, omit=OMIT, slices=26, smooth=12,
                     primitive=True, hexagon=True, clip=True, unordered=True,
                     prefixes=8, tight=True, families=True)
    assert all(data[k] == extra[k] for k in ('m', 'H', 'selected', 'period'))
    combined = [min(upper, extra['tails'][j]) for j, upper in enumerate(tails)]
    return schedule(data, combined)


def example():
    n = 2605808485100167
    factors, work, hits = control(n, P=2**26, hexagon=True, reflect=True)
    assert factors == [50500001, 51600167]
    assert hits == [(96, 108, 9727125132, [321], 0, 0, 195, 50500001)]
    a, t = hits[0][:2]
    g = gcd(a, 6)
    assert gcd(a, 385) == 1 and g == 6 and (a+t*n) % 12 == 0
    assert (a+t*n)//12 % g == 5 and (a//g+t//g*n) % 12 == 10
    return factors, work, hits


def verify():
    groups, total, report = certificate()
    _, prior, before = previous()
    old = budget()['old_records']
    assert report['records'] <= total and 146*total < 10*old
    assert 1000*total < 987*prior
    assert report['periods'] == before['periods'] == 2248560
    assert [i for i, t in enumerate(report['tails']) if t < before['tails'][i]] == list(range(4, 12))
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedRadix.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert groups == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    print('reference / rounded budget', old/total, 'prior saving %', 100*(1-total/prior))
    for part in ('babies', 'giants', 'records'):
        print(part, report[part], 'log2', log2(report[part]))
    print('rounded', total, 'log2', log2(total))
    print('toy', *example())


if __name__ == '__main__':
    verify()
