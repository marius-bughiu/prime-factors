"""Check the first nonzero bits of two exact Bernoulli gaps for small prime pairs."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path

from experiments.gap_coverage import primes_through
from experiments.regulator_trace_controls import jacobi


LIMIT = 1457
RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'negative-eight-tame-pair.json'


def reduced_class_number(discriminant):
    count = 0
    for a in range(1, isqrt(-discriminant // 3) + 1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b-discriminant, 4*a)
            if rem or a > c or (b < 0 and (a == c or b == -a)):
                continue
            count += gcd(gcd(a, b), c) == 1
    return count


def finite_gap(n, dyadic, tame):
    d = dyadic * n
    first = ninth = 0
    negative_classes = (3, 7) if dyadic == 4 else (5, 7)
    for a in range(1, d, 2):
        sign = tame[a % n]
        if a % 8 in negative_classes:
            sign = -sign
        first += sign*a
        ninth += sign*(-10*a**9 + 45*d*a**8 - 60*d**2*a**7 + 42*d**4*a**5
                       - 20*d**6*a**3 + 3*d**8*a)
    value, vn = divmod(ninth, 90*d)
    h, hn = divmod(-first, d)
    assert vn == hn == 0 and h == reduced_class_number(-d)
    return h, value-h


def euler_weight(m, a):
    return a**8 - 4*m*a**7 + 14*m**3*a**5 - 28*m**5*a**3 + 17*m**7*a


def quarter_values(n):
    """Evaluate both quarter-period sums from shared odd Jacobi representatives."""
    if n <= 1 or n % 8 != 1:
        raise ValueError('The quarter-period formula requires n > 1 and n equal to one modulo eight.')
    four = eight = 0
    for a in range(1, n, 2):
        symbol = jacobi(a, n)
        four += symbol * (1 if a % 4 == 1 else -1) * euler_weight(2*n, a)
        # The middle position n has zero Jacobi symbol for n > 1.
        for b in (a, 2*n-a):
            eight += symbol * (1 if b % 8 in (1, 3) else -1) * euler_weight(4*n, b)
    return four, eight


def ninth_bit_term(m):
    return sum(m*k//32 for k in range(1,16,2) if m*k%16 in (7,9)) % 2


def v2(x):
    if not x:
        raise ValueError('Zero has no finite 2-adic valuation.')
    return (abs(x) & -abs(x)).bit_length()-1


def study():
    primes = [p for p in primes_through(LIMIT//3) if p > 2]
    population = sorted((p*q, p, q) for p, q in combinations(primes, 2)
                        if p*q <= LIMIT and p*q % 8 == 1)
    counts = Counter()
    controls = []
    first_unequal = None
    for n, p, q in population:
        tame = [jacobi(a, n) for a in range(n)]
        h4, a = finite_gap(n, 4, tame)
        h8, b = finite_gap(n, 8, tame)
        assert quarter_values(n) == (h4+a, h8+b)
        assert a % 64 == b % 64 == (a+b) % 256 == 0
        assert (a//64)%2 == (b//64)%2 == (p%8 in (3,5))
        assert ((a+b)//256)%2 == (ninth_bit_term(p)+ninth_bit_term(q)+ninth_bit_term(n))%2
        va, vb = v2(a), v2(b)
        counts[f'{va},{vb}'] += 1
        if va != vb and first_unequal is None:
            first_unequal = n
        if n in (33, 217, LIMIT):
            controls.append(dict(n=n, primes=[p,q], class_numbers=[h4,h8], gaps=[str(a),str(b)],
                                 valuations=[va,vb], difference_valuation=v2(a-b),
                                 sum_valuation=v2(a+b)))
    return dict(max_product=LIMIT, products=len(population), valuations=dict(sorted(counts.items())),
                first_unequal=first_unequal, controls=controls,
                shared_quarter_jacobi_calls=sum((n-1)//2 for n, _, _ in population),
                odd_moment_terms=sum(6*n for n, _, _ in population))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('The paired negative-eight moment census differs.')
        print('Verified both moment formulas and the two leading residue predictions.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
