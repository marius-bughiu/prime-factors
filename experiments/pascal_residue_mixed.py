"""Decode a supplied prefix and suffix of one canonical Pascal residue.

The small census computes the binomial before forming either measurement.
The wide control uses an existing certified pair to supply the observation.
"""
from collections import Counter
import json
from math import comb, isqrt
from pathlib import Path

from experiments.pascal_residue_suffix import recover_suffix
from experiments.truncated_product import prime


def candidates(n, width, leading, trailing, high, low):
    """Produce positive trial integers using the product, widths and two readings."""
    bucket = 1 << (2*width-leading)
    z = high*bucket
    stride = 1 << (trailing+1)
    u, updates = recover_suffix(n, low, trailing)
    lower = max(1 << (width-1), isqrt(n-1)+1, isqrt(2*z)+3)
    upper = min((1 << width)-1, isqrt(2*(z+bucket-1))+3)
    first = lower+(2*u+1-lower) % stride
    coarse = range(first, upper+1, stride)
    refined = []
    for x in coarse:
        value = x*(x-1)*(x-2)-2*n
        if 2*z*x <= value < 2*(z+bucket)*x:
            refined.append(x)
    return list(coarse), refined, updates


def check(n, width, c, q, counts):
    for trailing in range(width-1):
        leading = width-2-trailing
        coarse, refined, updates = candidates(n, width, leading, trailing,
                                               c >> (2*width-leading), c % (1 << trailing))
        assert len(coarse) <= 4 and len(refined) <= 3
        assert [x for x in refined if n % x == 0] == [q]
        counts['readings'] += 1
        counts['coarse', len(coarse)] += 1
        counts['refined', len(refined)] += 1
        counts['max_updates'] = max(counts['max_updates'], updates)


def main():
    counts = Counter()
    for p in range(3, 128, 2):
        if not prime(p):
            continue
        width = p.bit_length()
        for q in range(p+2, 1 << width, 2):
            n = p*q
            if n.bit_length() != 2*width or not prime(q):
                continue
            c = comb(n-1, 2*isqrt(n)) % n
            check(n, width, c, q, counts)
            counts['products'] += 1
    print('Actual small products and mixed readings:', counts['products'], counts['readings'])
    print('Refined menu sizes and frequencies:',
          {i: counts['refined', i] for i in range(1, 4)})

    # The existing proof certifies the factors. They supply the observation
    # by its identity; its efficient acquisition from n is still open.
    source = Path(__file__).resolve().parents[1] / 'benchmarks' / 'binary-split-deficit-family.json'
    fixture = json.loads(source.read_text())
    p, q = sorted(map(int, fixture['factors']))
    n = int(fixture['n'])
    assert p*q == n and n.bit_length() == 2048 and p.bit_length() == q.bit_length() == 1024
    c = ((q-1)*(q-2)-2*p)//2
    wide = Counter()
    check(n, 1024, c, q, wide)
    assert wide['readings'] == 1023
    print('Full-width fixture, all prefix/suffix divisions:',
          {i: wide['refined', i] for i in range(1, 4)})
    low = c % (1 << 511)
    high = c >> (2048-511)
    coarse, refined, updates = candidates(n, 1024, 511, 511, high, low)
    assert (len(coarse), len(refined), refined.index(q)+1, updates) == (3, 3, 3, 9)
    print('511+511 supplied bits: three candidates, third divides, nine Newton updates.')


if __name__ == '__main__':
    main()
