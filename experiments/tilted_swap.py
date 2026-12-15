"""Fewer starting rows by removing 17 and 41 and adding 311."""
from math import log2, prod
from pathlib import Path
import re

from experiments.sieve_forecast import primes_through
from experiments.tilted_hexagon import parameters
from experiments.tilted_orbits import orbit_costs
from experiments.tilted_orientation import control
from experiments.tilted_pivot import shell_counts
from experiments.tilted_pivot_budget import certificate as previous
from experiments.tilted_prefix import group_bounds
from experiments.tilted_primitive import OPTIONS
from experiments.tilted_trace_schedule import best_schedule, budget
from experiments.tilted_trace_sieve_counts import forecast, up


OMIT = (17,41)
PRIMES = tuple(p for p in primes_through(311)[2:] if p not in OMIT)
SELECTED = tuple(p for p in PRIMES if p>=19)
LIMIT = 2**413


def bounds(omit=OMIT):
    choices = [forecast(endpoint=311, first=19, omit=omit, slices=b, smooth=h, parity=parity,
                        primitive=True, hexagon=True, clip=True, unordered=True, prefixes=8,
                        tight=True) for b,h,parity in OPTIONS]
    a = choices[0]
    tails = [min(c['tails'][k] for c in choices) for k in a['tails']]
    return a, tails


def schedule(data, tails):
    M, H = data['period'], data['H']
    T = up(2*H+M-2, M)
    A = shell_counts(data['selected'])
    assert len(A)==len(tails)==57 and sum(A)==M
    assert 2*H+M-2 <= T*M < LIMIT
    result = best_schedule(T,A,tails)
    groups,total = group_bounds(T,A,tails,result['chunks'])
    return groups,total,dict(periods=T, period=M, cells=A, tails=tails, **result)


def certificate():
    data,tails = bounds()
    assert data['m'] == prod(PRIMES) and tuple(data['selected']) == SELECTED
    assert data['period'] == prod(SELECTED)
    assert parameters(data['m'],2**1024)[2] == data['H']
    assert tails[0] == orbit_costs(PRIMES)['outputs']
    return schedule(data,tails)


def example():
    n = 644000024055000209
    result = []
    for primes in ((13,11,7,5),(17,13,11)):
        factors,work,hits = control(n,2**30,primes,(13,11),hexagon=True,reflect=True)
        assert factors == [800000011,805000019]
        result.append((factors,work,hits))
    assert result[1][2] == [(93,15,59951993940,[1669],0,0,187,800000011)]
    return result


def verify():
    groups,total,report = certificate()
    prior = previous()[1]
    old = budget()['old_records']
    assert report['records'] <= total and 144*total < 10*old
    assert 1000*total < 853*prior
    assert report['periods']==2248560
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedSwap.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert groups == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    before = orbit_costs(primes_through(307)[2:])
    setup = orbit_costs(PRIMES)
    assert 10000*setup['outputs'] < 4844*(before['units']//2)
    assert 1000*setup['edges'] < 1004*setup['outputs']
    assert (65*(6*setup['m'])**2).bit_length()+1==821
    print('starting rows', setup['outputs'], 'saving %',100*(1-setup['outputs']/before['outputs']))
    print('digits',setup['edges'],'inverse digits',setup['digit_inverses'])
    print('reference / rounded budget',old/total,'prior saving %',100*(1-total/prior))
    print('padded exponent log2',log2(report['periods']*report['period']))
    for part in ('babies','giants','records'):
        print(part, report[part], 'log2',log2(report[part]))
    print('rounded', total, 'log2',log2(total))
    for omitted in ((17,29),(17,37),OMIT):
        _,price,res = schedule(*bounds(omitted))
        print(omitted,'starting rows log2', log2(res['tails'][0]),'rounded log2', log2(price))
    for replay in example():
        print('toy', *replay)


if __name__ == '__main__':
    verify()
