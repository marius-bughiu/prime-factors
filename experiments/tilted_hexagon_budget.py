"""Price the two tables and replay both weight choices on the same small products."""
from collections import Counter
from math import isqrt, log2
from pathlib import Path
import re

from experiments.sieve_forecast import primes_through
from experiments.tilted_hexagon import verify as verify_geometry
from experiments.tilted_orientation import certificate, control
from experiments.tilted_trace_schedule import budget


def grid(*, compare_reflection=False):
    """Compare every pair in a fixed sample. Keep order-check failures visible."""
    small = primes_through(isqrt(52_000_000))
    def sample(start):
        ps = []
        for n in range(start+1, 52_000_000, 2):
            if all(n%p for p in small):
                ps.append(n)
            if len(ps)==8:
                return ps
        raise AssertionError('missing sample')
    totals = [Counter(), Counter()]
    states = Counter()
    modes = ((True,False),(True,True)) if compare_reflection else ((False,False),(True,False))
    for p in sample(50_500_000):
        for q in sample(51_600_000):
            checks = []
            for hexagon, reflect in modes:
                try:
                    fs,work,_ = control(p*q,P=2**26,hexagon=hexagon,reflect=reflect)
                except ValueError as exc:
                    if 'order check' not in str(exc):
                        raise
                    checks.append(None)
                else:
                    assert fs==[p,q]
                    checks.append(work)
            states[tuple(w is not None for w in checks)]+=1
            if all(checks):
                for tally,work in zip(totals,checks):
                    tally.update(work)
    return states,totals


def verify():
    verify_geometry()
    blocks, total, report = certificate(hexagon=True)
    _, prior, _ = certificate()
    old = budget()['old_records']
    assert report['records'] <= total and 108*total < 10*old
    assert 1000*total < 951*prior
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedSliceMass.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert blocks == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    print(len(blocks), 'groups, previous / rounded budget', old/total)
    for part in ('babies', 'giants', 'records'):
        print(part, report[part], 'log2', log2(report[part]))
    print('rounded', total, 'log2', log2(total), 'saving %', 100*(prior-total)/prior)
    print('output rows', report['setup']['outputs'], 'CRT edges', report['setup']['edges'])
    factors, work, matches = control(2605826160100517, P=2**26, hexagon=True)
    assert factors == [50500001,51600517]
    assert matches == [(89,83,7947957096,[122],0,0,235,51600517)]
    print('replay', factors, work, matches)
    states, (prior, new) = grid()
    assert states == {(True,True):64}
    assert (prior['pairs'],new['pairs']) == (3795780,2987268)
    print('order tests passed in both searches', states[True,True])
    print('39/40',prior)
    print('hexagon',new)


if __name__ == '__main__':
    verify()
