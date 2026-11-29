"""Replay paired even-order special-value congruences on five fixed odd products."""

import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path

from experiments.regulator_trace_controls import jacobi


PRODUCTS = (33, 65, 161, 697, 1457)
ORDERS = ((0, 2), (2, 6), (4, 12), (2, 18), (6, 38), (2, 14), (6, 70))
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'even-moment-pair-bounds.json'


def bernoulli_numbers(degree):
    """Use sum_{j=0}^k binomial(k+1,j) B_j=0 for k≥1, including B_1=−1/2."""
    values = [Fraction(1)]
    for k in range(1, degree+1):
        total = sum(comb(k+1, j)*values[j] for j in range(k))
        values.append(-total/(k+1))
    return values


def native_values(n, dyadic, tame, orders, bernoulli):
    """Compute exact signed power sums on the native period, then contract B_{u+1}(x)."""
    d = dyadic*n
    top = max(orders)+1
    totals = [0]*(top+1)
    negatives = (3, 7) if dyadic == 4 else (5, 7)
    units = 0
    for a in range(1, d, 2):
        sign = tame[a % n]
        if not sign:
            continue
        units += 1
        if a % 8 in negatives:
            sign = -sign
        power = sign
        totals[0] += sign
        for exponent in range(1, top+1):
            power *= a
            totals[exponent] += power
    result = {}
    for u in orders:
        degree = u+1
        numerator = sum(comb(degree, r)*bernoulli[r]*d**r*totals[degree-r]
                        for r in range(degree+1))
        value = -numerator/(degree*d)
        if value.denominator != 1:
            raise ArithmeticError('Expected an integral value for these quadratic discriminants.')
        result[u] = value.numerator
    return result, units*top


def progression_weights(n, t, tame):
    """One full first moment for each odd j, independent of the Bernoulli recurrence."""
    step = t % n
    weights = []
    for j in range(1, t, 2):
        residue, weight = j % n, 0
        for i in range(n):
            weight += i*tame[residue]
            residue = (residue+step) % n
        weights.append(weight)
    return weights


def menus(weights, lower, upper):
    four = eight = 0
    for index, w in enumerate(weights):
        j = 2*index+1
        contribution = w*(j**upper-j**lower)
        four += contribution if j % 4 == 1 else -contribution
        eight += contribution if j % 8 in (1,3) else -contribution
    return four, eight


def valuation(value):
    return (abs(value) & -abs(value)).bit_length()-1 if value else None


def surplus_controls(bernoulli):
    """Same spacing at different starting orders, selected for unequal excess valuations."""
    controls = []
    for n in (3017,3281):
        tame = [jacobi(j,n) for j in range(n)]
        four, _ = native_values(n,4,tame,(0,2,4),bernoulli)
        eight, _ = native_values(n,8,tame,(0,2,4),bernoulli)
        weights = progression_weights(n,64,tame)
        checked = []
        for v,u in ((0,2),(2,4)):
            a, b = four[u]-four[v], eight[u]-eight[v]
            m4, m8 = menus(weights,v,u)
            assert (n*a+m4) % 64 == (n*b+m8) % 64 == 0
            checked.append([valuation(x) for x in (a,b,a+b)])
        controls.append(dict(n=n,orders=[[0,2],[2,4]],valuations=checked))
    return controls


def study():
    exponents = sorted({u for pair in ORDERS for u in pair})
    bernoulli = bernoulli_numbers(max(exponents)+1)
    rows = []
    for lower, upper in ORDERS:
        s = valuation(upper-lower)
        rows.append(dict(orders=[lower,upper], s=s, odd_step=(upper-lower)//2**s,
                         required=[s+3,s+3,s+5], valuations=[],
                         min_transfer_valuations=[None,None]))
    costs, example = [], {}
    for n in PRODUCTS:
        tame = [jacobi(j,n) for j in range(n)]
        four, mult4 = native_values(n,4,tame,exponents,bernoulli)
        eight, mult8 = native_values(n,8,tame,exponents,bernoulli)
        periods = sorted({1 << (row['s']+5+extra) for row in rows for extra in (0,1)})
        weights = {t:progression_weights(n,t,tame) for t in periods}
        for row in rows:
            lower, upper = row['orders']
            u = 1 << (row['s']+5)
            a, b = four[upper]-four[lower], eight[upper]-eight[lower]
            observed = [valuation(x) for x in (a,b,a+b)]
            assert all(x is None or x >= y for x,y in zip(observed,row['required']))
            row['valuations'].append(observed)
            for extra, t in enumerate((u,2*u)):
                menu4, menu8 = menus(weights[t],lower,upper)
                assert all(x % (1 << k) == 0 for x,k in zip((menu4,menu8,menu4+menu8),row['required']))
                errors = (n*a+menu4,n*b+menu8)
                assert all(value % t == 0 for value in errors)
                finite = [valuation(x) for x in errors if x]
                if finite:
                    old = row['min_transfer_valuations'][extra]
                    row['min_transfer_valuations'][extra] = min(finite if old is None else finite+[old])
                if n==33 and (lower,upper)==(2,6) and extra==0:
                    example = dict(n=n,orders=[lower,upper],native4=[str(four[lower]),str(four[upper])],
                                   native8=[str(eight[lower]),str(eight[upper])],period=t,
                                   menu4=str(menu4),menu8=str(menu8))
        costs.append(dict(n=n,jacobi_table_entries=n,native_odd_positions=6*n,
                          native_unit_power_multiplications=mult4+mult8,
                          progression_terms=n*sum(t//2 for t in periods)))
    return dict(products=list(PRODUCTS),progression_periods=periods,rows=rows,
                worked_example=example,costs=costs,surplus_controls=surplus_controls(bernoulli))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('The exact paired even-moment receipt differs.')
        print('Verified exact rational special values and both progression menus at all 35 main choices and four surplus controls.')
    else:
        print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
