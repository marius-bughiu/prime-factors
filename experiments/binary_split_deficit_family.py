"""One-square deficit-family control and complete small matched populations.

python3 -m experiments.binary_split_deficit_family --check also checks the
fresh full-width factorization in Lean. --reselect replays the separate
construction of the example; its inputs do not enter the one-square trial.
"""
import argparse
from collections import Counter
import json
from math import isqrt
from pathlib import Path

from experiments.binary_split_rank_block import check_certificate, cross_readout, upper_residual
from experiments.binary_split_square import split_cost
from experiments.sparse_complement_receipt import trace_witness
from scripts.factor import certificate_witness, primes_through

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'benchmarks/binary-split-deficit-family.json'
PROOF = ROOT / 'build/site/proofs/binary-split-deficit-family-2048.lean'


def weight(n):
    return bin(n).count('1')


def normalized_readout(n):
    """The public coefficient comparison on the declared synthetic inputs."""
    b = (n + 1) & -(n + 1)
    g = (n + 1) // b
    difference = (-g) % b
    coefficient = (g + difference) // b
    delta = difference**2 + 4*coefficient
    total = isqrt(delta)
    factors = ((total + difference)//2*b + 1, (total - difference)//2*b - 1)
    if total**2 != delta or min(factors) < 2 or factors[0]*factors[1] != n:
        return None, delta.bit_length()
    return sorted(factors), delta.bit_length()


def reselect():
    """Reproduce the fixed coefficient searches, outside the readout path."""
    cap, scale = 2**42, 2**982
    trial = primes_through(4096)

    def probable(n):
        return all(n % r for r in trial) and pow(2, n - 1, n) == 1

    for x in range(2**16 - 3001, 2**16 - 1):
        p = (cap - x) * scale + 1
        if weight(x) >= 7 and probable(p) and certificate_witness(p) is not None:
            break
    else:
        raise ValueError('Predecessor search exhausted')
    allowed = (2**23 - 1) & ~(2 * x)
    difference = allowed
    while difference:
        y = x + difference
        if (difference % 2 and x*y <= cap and weight(difference) >= 8 and weight(y) >= 8):
            q = (cap - y) * scale - 1
            if probable(q) and trace_witness(q) is not None:
                return x, y, sorted((p, q))
        difference = (difference - 1) & allowed
    raise ValueError('Successor search exhausted')


def census():
    """All full-width products on the predeclared grids, before masking by the promise."""
    expected = {6: (14, 2, 3, 10), 7: (50, 4, 12, 39), 8: (103, 1, 4, 61),
                9: (554, 3, 21, 356), 10: (1632, 5, 18, 1086)}
    print('head bits | eligible | guaranteed | submask hits | normalized scale hits')
    for h, row in expected.items():
        head, scale = 2**h, 2**(h + 2)
        width = 2*h + 2
        trial = primes_through(isqrt(head*scale))

        def prime(n):
            return all(n % r for r in trial if r*r <= n)

        left = [(x, (head-x)*scale+1) for x in range(1, head//2)]
        right = [(y, (head-y)*scale-1) for y in range(1, head//2)]
        left = [(x, p) for x, p in left if prime(p)]
        right = [(y, q) for y, q in right if prime(q)]
        counts = Counter()
        for x, p in left:
            for y, q in right:
                n = p*q
                if x >= y or n.bit_length() != 2*width:
                    continue
                difference = y-x
                r = p+q-2
                hit = upper_residual(n, width, 8) == r
                current = split_cost(n-1, r)
                assert current == split_cost(2*(head-x)-1, difference)
                assert (current == 0) == (difference & (2*x) == 0)
                certified = difference % 2 == 1 and current == 0 and x*y <= head
                assert not certified or hit
                counts['pairs'] += 1
                counts['guarantees'] += certified
                counts['hits'] += hit
                normalized, _ = normalized_readout(n)
                normalized_hit = normalized == [q, p]
                counts['scale'] += normalized_hit
                assert not difference % 2 or normalized_hit
                assert not hit or normalized_hit
                if h == 7:
                    # Each input drops just one of the three sufficient conditions.
                    for name, pair in [('overlap', (2, 41)), ('even', (2, 58)),
                                       ('large_product', (30, 31))]:
                        if (x, y) == pair:
                            assert not hit
                            counts[name] += 1
        values = tuple(counts[i] for i in ('pairs', 'guarantees', 'hits', 'scale'))
        assert values == row
        if h == 7:
            assert all(counts[i] == 1 for i in ('overlap', 'even', 'large_product'))
        print(h, *values, sep=' | ')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--reselect', action='store_true')
    args = parser.parse_args()
    case = json.loads(FIXTURE.read_text())
    n = int(case['n'])
    # The previously fixed readout takes only the product.
    factors = cross_readout(n)
    assert list(map(str, factors)) == case['factors']
    p, q = factors[1], factors[0]
    h, k, x, y = (case[key] for key in ('head_bits', 'scale_bits', 'x', 'y'))
    head, scale = 2**h, 2**k
    assert (p, q) == ((head-x)*scale+1, (head-y)*scale-1)
    assert x*y <= head and (y-x) & (2*x) == 0 and (y-x) % 2 == 1
    cap = head*scale-1
    slack = (cap-p)*(cap-q)//cap
    assert slack == cap+n//cap-p-q
    data = dict(current_cost=split_cost(n-1, p+q-2), next_cost=split_cost(2*(head-x), y-x),
                slack_bits=slack.bit_length(), reverse_fermat_rank_bits=(slack//8+1).bit_length(),
                ordinary_fermat_rank_bits=((p+q)//2-isqrt(n-1)).bit_length(), descending_square_tests=1)
    assert data == case['expected']
    print(case['id'], data)
    normalized, small_bits = normalized_readout(n)
    assert normalized == factors and small_bits == ((2*head-x-y)**2).bit_length()
    full_bits = (((p-q)//2)**2).bit_length()
    print('Square-root operand widths:', full_bits, 'bits for the submask,', small_bits,
          'bits after normalization')
    census()
    if args.reselect:
        assert reselect() == (x, y, factors)
        print('Reproduced the construction of both primes')
    if args.check:
        check_certificate(n, factors, output=PROOF)


if __name__ == '__main__':
    main()
