"""Measure triangular smoothing in the fixed 307#/6 tilted schedule.

The comparison keeps the prefix multiplier 4 and the prime selection fixed.
The lower certificate is only for varying two smoothing parameters inside
this particular budget formula. It is not a bound on factoring complexity.
"""
from math import log2, prod

from experiments.sieve_forecast import coefficients, primes_through
from experiments.tilted_trace_schedule import best_schedule, factor_control, shells, up
from experiments.tilted_trace_sieve_counts import forecast, root_up


def schedule(data, tails):
    T = up(2*data['H']+data['period']-2, data['period'])
    population = shells(data['selected'])
    return best_schedule(T, population, [data['phi']]+[tails[j] for j in range(1,len(population))])


def budget(smooth=12, slices=16, compress=True):
    data = forecast(307, 19, compress=compress, smooth=smooth, slices=slices)
    return dict(smooth=smooth, slices=slices, compress=compress,
                eighth_tail=data['tails'][8], **schedule(data, data['tails']))


def parameter_floor():
    """Lower-bound the formula by its second Euler term alone.

    This uses no analytic inequality. For every b,R>=1, the continuous
    minima of b*(a/b+c)^6 and (R+1)^13/R^12 occur at 5a/c and 12.
    Round each multiplier and Euler coefficient downwards, then minimize
    over the same nondecreasing chunk schedules as the actual upper bound.
    """
    data = forecast(307, 19, smooth=12)
    m, K = data['m'], data['K']
    # C*Q'^6 >= 12 * (13^13 / 12^12) * (6^6 / 5^5)
    #              * (K²/12) * (2*m*K/(K+1))^5.
    numerator = 13**13 * 6**6 * K*K * (2*m*K)**5
    denominator = 12**12 * 5**5 * (K+1)**5

    def floor_root(a, b):
        return root_up(a+1, b, 7)-1

    factor = 4*floor_root(numerator, denominator)
    scale = 2**48

    def local(p):
        a,b = (p+1)//2, (p-3)//2
        return (floor_root(scale**7*(p+1), 1),
                floor_root((scale*a)**7, p**12) + floor_root((scale*2*b)**7, p**18))

    ps = primes_through(307)[2:]
    assert prod(ps) == m
    counts = coefficients(ps, set(data['selected']), local)
    tails = {j: min(data['phi'], factor*sum(counts[j:])//scale**len(ps))
             for j in range(1, len(counts))}
    return schedule(data, tails)['records']


def check_boxes():
    """Test individual box sums and covers, including repeated full periods."""
    tested = 0
    for primes in ((5,), (7,), (5,7), (5,7,11)):
        d = prod(primes)
        signs = [prod(({0: 0, 1: 1}.get(pow(x, (p-1)//2, p), -1)) for p in primes)
                 for x in range(d)]
        for R in (1, 3, 12):
            for U in (0, 1, 2, 13, d-1, d, d+1, 2*d+3):
                J = max(1,up(U,R))
                A = U+J-1
                assert R*A <= (R+1)*U and A <= (R+1)*J
                # Multiplicity of the offset x+y-(J-1) in the two boxes.
                weight = [max(0,min(i+1, A, J, A+J-1-i)) for i in range(A+J-1)]
                assert sum(weight) == A*J and all(k == J for k in weight[J-1:J-1+U])
                for start in range(min(12,d)):
                    total = sum(k*signs[(start+12*(i-J+1)) % d] for i,k in enumerate(weight))
                    assert total**2 <= d*A*J <= d*(R+1)*J*J
                    tested += 1
    return tested


def main():
    small = factor_control(3237553400189)
    assert small['factors'] == [1750009, 1850021]
    assert (small['babies'], small['giants'], small['pair_gcds']) == (88, 24, 2112)
    print('Product-only control', small)
    print('Independent box comparisons', check_boxes())
    for merge in (True, False):
        plain = budget(0, 16, merge)
        smooth = budget(12, 16, merge)
        assert smooth['records'] < plain['records']
        assert smooth['records'] < 2**405
        print('merge', merge, 'before, after log2 records',
              *(log2(x['records']) for x in (plain, smooth)))
        print('smoothed records', smooth['records'], '8-failure tail', smooth['eighth_tail'])
    floor = parameter_floor()
    assert 2**404 < floor <= budget()['records']
    print('two-parameter formula floor', floor, 'log2', log2(floor))
    examples = [budget(r,b) for r,b in ((6,16), (12,16), (24,16), (12,24), (12,32))]
    for row in examples:
        assert floor <= row['records']
        print('smoothing denominator, slices, log2 records',
              row['smooth'], row['slices'], log2(row['records']))


if __name__ == '__main__':
    main()
