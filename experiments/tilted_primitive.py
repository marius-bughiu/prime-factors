"""Sharper counts for the same public hexagon search, using primitive directions."""
from math import gcd, log2
from pathlib import Path
import re

from experiments.tilted_orientation import certificate as hex_certificate, control, schedule
from experiments.tilted_prefix import group_bounds
from experiments.tilted_trace_schedule import budget
from experiments.tilted_trace_sieve_counts import forecast


# Each bound applies to the same set of rows. These choices only affect
# the counting proof, so their pointwise minimum still bounds every tail.
OPTIONS = ((26,12,True), (8,6,True), (1,3,False))


def estimate(slices, smooth, parity, *, primitive=True):
    return forecast(first=19, smooth=smooth, slices=slices, tight=True, clip=True,
                    unordered=True, prefixes=8, hexagon=True, primitive=primitive, parity=parity)


def certificate():
    choices = [estimate(*args) for args in OPTIONS]
    a = choices[0]
    for b in choices[1:]:
        assert all(a[k] == b[k] for k in a if k != 'tails')
    tails = {k:min(c['tails'][k] for c in choices) for k in a['tails']}
    report = schedule(dict(a, tails=tails), hexagon=True)
    blocks, total = group_bounds(report['periods'], report['cells'],
                                 report['tails'], report['chunks'])
    return blocks, total, report


def example():
    n, m, j = 2605804809702109, 385, 377
    factors, work, hits = control(n, P=2**26, hexagon=True)
    assert factors == [50500057,51600037]
    assert hits == [(66,66,5746091604,[377],1,b,279,n) for b in range(2)]
    a,t = hits[0][:2]
    s = (12*((j*j+1)*pow(12,-1,m)%m)-1)*pow(n,-1,12*m)%(12*m)
    z, rem = divmod(t-s*a,12*m)
    assert (s,z,rem) == (71,-1,0) and gcd(a,z) == 1
    assert a%2 == 0 and (a+t*n)%24 == 12
    d = gcd(a,m)
    assert d == 11 and gcd(t,m) == d
    u,v = a//d,t//d
    arg = range(1,d)
    fixed = {r for r in arg if (u*r*r-v*n)%d == 0}
    assert fixed == {2,9} and j%d not in fixed
    images = {(u*r+v*n*pow(r,-1,d))%d for r in arg if r not in fixed}
    assert images == {3,4,7,8}
    return factors, work, hits


def verify():
    blocks, total, report = certificate()
    _, prior, _ = hex_certificate(hexagon=True)
    old = budget()['old_records']
    assert report['records'] <= total and 114*total < 10*old
    assert 20*total < 19*prior
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedPrimitive.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert blocks == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    for nonfixed, parity in ((False,False),(False,True),(True,False),(True,True)):
        data = estimate(28,12,parity,primitive=nonfixed)
        count = schedule(data, hexagon=True)['records']
        print('exclude fixed',nonfixed,'use parity',parity,'log2',log2(count))
    print(len(blocks), 'groups, original / rounded budget', old/total)
    for part in ('babies', 'giants', 'records'):
        print(part, report[part], 'log2', log2(report[part]))
    print('rounded', total, 'log2', log2(total), 'saving %', 100*(prior-total)/prior)
    print('replay', *example())


if __name__ == '__main__':
    verify()
