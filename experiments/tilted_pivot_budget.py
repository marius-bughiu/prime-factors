"""Verify the adaptive reflection schedule and replay the common sample."""
from math import log2
from pathlib import Path
import re

from experiments.tilted_hexagon_budget import grid
from experiments.tilted_orientation import control
from experiments.tilted_pivot import shell_counts
from experiments.tilted_prefix import group_bounds
from experiments.tilted_primitive import certificate as previous
from experiments.tilted_trace_schedule import best_schedule, budget
from experiments.sieve_forecast import coefficients, primes_through


def fixed_counts(primes):
    """The comparison policy always uses the same prime, even if it fails."""
    pivot = max(p for p in primes if p%4 == 3)
    def step(p):
        misses = (p-1)//2 if p == pivot else (p+1)//4
        return p-misses,misses
    return coefficients(primes, set(primes), step)


def certificate():
    _, prior, report = previous()
    T, tails = report['periods'], report['tails']
    ps = primes_through(307)[7:]
    assert len(ps)==56 and ps[0]==19
    A = shell_counts(ps)
    assert sum(A)==report['period']
    chosen = best_schedule(T,A,tails)
    fixed = best_schedule(T,fixed_counts(ps),tails)
    blocks,total = group_bounds(T,A,tails,chosen['chunks'])
    assert chosen['records'] <= total < fixed['records'] < report['records'] <= prior
    return blocks,total,chosen,fixed,prior


def example():
    n = 2605801920100037
    factors,work,hits = control(n,P=2**26,hexagon=True,reflect=True)
    assert factors == [50500001,51600037]
    assert hits == [(110,110,10405687380,[321,167],1,0,232,n)]
    assert (work['pivot_11'],work['pivot_7'],work['reflections']) == (80,20,62)
    return factors,work,hits


def verify():
    blocks,total,chosen,fixed,prior = certificate()
    old = budget()['old_records']
    assert 12*total < old and 1000*total < 926*prior
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedPivotBudget.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert blocks == [tuple(map(int, row)) for row in rows]
    assert f'chargeAt duration 0 plan * 2^360 = {total}' in source
    print(len(blocks), 'groups, previous / rounded budget', old/total)
    print('fixed pivot log2',log2(fixed['records']))
    for part in ('babies', 'giants', 'records'):
        print(part, chosen[part], 'log2', log2(chosen[part]))
    print('rounded', total, 'log2', log2(total), 'saving %', 100*(prior-total)/prior)
    print('replay', *example())
    states,(ordinary,adaptive) = grid(compare_reflection=True)
    assert states == {(True,True):64}
    assert (ordinary['pairs'],adaptive['pairs']) == (2987268,2564292)
    print('both order checks passed',states[True,True])
    print('ordinary',ordinary)
    print('adaptive',adaptive)


if __name__ == '__main__':
    verify()
