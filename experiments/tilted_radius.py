"""Count rows simultaneously by the number of failed digits and their trace width."""
from itertools import accumulate
from math import log2, prod
from pathlib import Path
import re

from experiments.tilted_hexagon import parameters
from experiments.tilted_lifted import PLAN, certificate as lifted, run
from experiments.tilted_phases import certificate as reference
from experiments.tilted_swap import PRIMES, SELECTED
from experiments.tilted_trace_sieve_counts import forecast, up

BINS = 24
UNIT = 2**360


def spans(D, bins):
    return [(b*(D+1)-1)//bins for b in range(1,bins+1)]


def bounds(bins=BINS):
    """Shell j contains all rows in levels strictly greater than j."""
    prior = reference()[2]['tails']
    result = [prior]
    for j in range(1,bins):
        rep = forecast(endpoint=311,first=19,omit=(17,41),slices=30,smooth=15,
                       primitive=True,hexagon=True,clip=True,unordered=True,prefixes=8,
                       tight=True,families=True,phases=True,outer=(j,bins))
        result.append([min(x,rep['tails'][i]) for i,x in enumerate(result[-1])])
    return result


def charge(tails, groups, unit=UNIT):
    """Majorize each difference by its running maximum before differencing in radius."""
    previous = [0]*len(tails)
    total = start = 0
    matrix = []
    for last,counts in groups:
        assert start <= last and len(counts)==len(previous)
        row = [up(t[start],unit) for t in tails]
        matrix.append(row)
        excess = list(accumulate((max(0,x-y) for x,y in zip(counts,previous)),max))
        total += sum((x-y)*t for x,y,t in zip(excess,[0]+excess,row))
        previous,start = counts,last+1
    assert start == len(tails[0])
    return total*unit,matrix


def certificate(bins=BINS):
    prior, report = lifted()
    M = prod(SELECTED)
    ds = spans(2*parameters(prod(PRIMES),2**1024)[2]-2,bins)
    groups = []
    for last,q,c,w in PLAN:
        counts = [up(d+q*M,w*M) for d in ds]
        assert 0 < min(counts) <= max(counts) <= c
        groups.append((last,counts))
    giants,matrix = charge(bounds(bins),groups)
    return giants+report['babies'], dict(prior=prior,giants=giants,babies=report['babies'],
                                         original=report['giants'],matrix=matrix)


def replay(n, bins=BINS):
    return run(n,2**26,(11,7),(11,7),(7,17),2,
               [(0,119,1,238),(1,7,3,21),(2,1,9,6)],bins=bins)
