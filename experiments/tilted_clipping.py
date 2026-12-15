"""Check the six adjusted factors and compare schedules on identical inputs."""
from itertools import combinations
from math import log2, prod

from experiments.sieve_forecast import primes_through
from experiments.tilted_smoothing import schedule
from experiments.tilted_trace_schedule import factor_control
from experiments.tilted_trace_sieve_counts import forecast


def check_thresholds():
    """Exhaust positions of the crossing and all subsets of the six largest primes."""
    primes = primes_through(307)[2:]
    top = primes[-6:]
    remaining = [p for p in primes[:-6] if p >= 128]
    checked = 0
    for n in range(7):
        for chosen in combinations(top, n):
            row = remaining + list(chosen)
            B = prod(128 if p in top else p+1 for p in row)
            for i, p in enumerate(row):
                s = len(row)-i
                x = prod(q+1 for q in row[:i])
                for z in (x, x*(p+1)):
                    cost = 2**s*(z+x)
                    assert (64*(cost-16*z))**7 <= 129**7*B*z**6
                    checked += 1
    return checked


def main():
    print('Endpoint checks', check_thresholds())
    records = []
    for clip in (False, True):
        data = forecast(first=19, smooth=12, slices=16, tight=True, clip=clip)
        price = schedule(data, data['tails'])
        records.append(price['records'])
        print('clip', clip, 'log2 records', log2(records[-1]), 'records', records[-1])
    assert 95*records[0] < 100*records[1] < 96*records[0]
    tiny = factor_control(3237574400297)
    assert tiny['factors'] == [1750009, 1850033]
    assert (tiny['babies'], tiny['giants'], tiny['pair_gcds']) == (88, 24, 2112)
    print('Separate product-only replay', tiny)


if __name__ == '__main__':
    main()
