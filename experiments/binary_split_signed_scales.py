"""Reproduce the two-orientation exact-square census on small prime pairs."""

import argparse
import json
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

from scripts.factor import primes_through


ROOT = Path(__file__).resolve().parents[1]
CROSS = int(
    '2419041518912098349218485939083197436850971387228506994900271084585554516318590376063900160949697884'
    '9424976907957067956940008283678606095588094228568188903651639572615017916773609813618126193811348614'
    '1665453656137637959607682635040326491802547840328435234702568193111516949902453467695115560960817672'
    '0443752783538813384223808418163956440668974657977096709312797756885430552006477916779862675826163874'
    '2925947405959430493565846311768028427158527023802537669299858819782940953068990166871952103985019772'
    '7914763636706173542553973609343204844255082887608071596437314883396495583431711674538495452145375112'
    '36040433841733631'
)
PROOF = ROOT / 'build/site/proofs/binary-split-signed-subscale-2048.lean'


def candidates(n, b):
    g = (n+1)//b
    for x in sorted({(-g) % b, -(g % b)}):
        delta = x*x + 4*((g+x)//b)
        result = None
        if delta >= 0:
            w = isqrt(delta)
            if w*w == delta:
                plus, minus = ((w+x)//2)*b+1, ((w-x)//2)*b-1
                if min(plus, minus) > 1 and plus*minus == n:
                    result = plus, minus
        yield x, result


def read(n, b):
    for x, result in candidates(n, b):
        if result is not None:
            yield b, x, *result


def reference(plus, minus):
    """Use the true factors only in the independent classification."""
    common = gcd(plus-1, minus+1)
    b = 2
    while common % b == 0:
        diff = plus-minus-2
        if abs(diff) < b*b:
            yield b, diff//b, plus, minus
        b *= 2


def census(bits):
    primes = [p for p in primes_through((1 << bits)-1) if p.bit_length() == bits]
    totals = [0]*7
    for p, q in combinations(primes, 2):
        n = p*q
        if n.bit_length() != 2*bits:
            continue
        m = (n+1) & -(n+1)
        hits = {entry for k in range(1, m.bit_length()) for entry in read(n, 1 << k)}
        assert hits == set(reference(p, q)) | set(reference(q, p))
        flags = (True, any(b == m and x >= 0 for b, x, _, _ in hits),
                 any(b == m for b, _, _, _ in hits), any(x >= 0 for _, x, _, _ in hits),
                 bool(hits), bool(hits) and all(b < m for b, _, _, _ in hits) and q-p == 2,
                 bool(hits) and all(b < m for b, _, _, _ in hits) and q-p != 2)
        totals = [total+flag for total, flag in zip(totals, flags)]
    return tuple(totals)


def cross_control(check):
    n = CROSS
    maximum = ((n+1) & -(n+1)).bit_length()-1
    assert n.bit_length() == 2048 and maximum == 519
    def ladder():
        for k in range(min(maximum, 1023), maximum//2, -1):
            for x, result in candidates(n, 1 << k):
                yield k, x, result

    # This first pass stops immediately at the first positive square.
    first, factors = next((i, sorted(result)) for i, (_, _, result) in enumerate(ladder(), 1)
                          if result is not None)
    # The independent complete run measures coverage and checks both orientations.
    exponents = []
    for trials, (k, x, result) in enumerate(ladder(), 1):
        if result is not None:
            assert x < 0 and sorted(result) == factors
            exponents.append(k)
    assert exponents == list(range(516, 510, -1)) and first == 7 and trials == 520
    p, q = factors
    assert p*q == n and ((p+q)//2-isqrt(n-1)).bit_length() == 1018
    for prime, source, case in (
            (p, 'weighted-crowding', 'weighted-crowding-five-constructed-2048'),
            (q, 'sparse-complement-positions', 'sparse-complement-cyclic-carry-2048')):
        bank = json.loads((ROOT / 'benchmarks' / (source + '.json')).read_text())
        record = next(row for row in bank if row['id'] == case)
        assert int(record['factors'][0]) == prime
    print('2048-bit synthetic cross: first square', first, 'of', trials,
          'across the non-twin window; accepting exponents', exponents)
    if check:
        from experiments.binary_split_rank_block import check_certificate
        check_certificate(n, factors, output=PROOF)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='emit the checked full-width product and primality proof')
    args = parser.parse_args()
    rows = {8: (148, 13, 21, 18, 25, 3, 1),
            10: (1718, 47, 77, 69, 112, 2, 33),
            12: (19546, 142, 248, 212, 365, 15, 102),
            14: (228713, 730, 1355, 1012, 1873, 27, 491)}
    print('bits | eligible | max/+ | max/either | all/+ | all/either | extra twins | extra other')
    for bits, expected in rows.items():
        counts = census(bits)
        assert counts == expected
        print(bits, *counts, sep=' | ')

    n = 141304831
    m = (n+1) & -(n+1)
    hits = [entry for k in range(1, m.bit_length()) for entry in read(n, 1 << k)]
    assert m == 1024 and hits == [(128, 56, 16001, 8831)]
    _, _, q, p = hits[0]
    assert (p+q)//2-isqrt(n-1) == 529
    # Deliberately chosen as the largest ordinary Fermat count in the last
    # row among non-twins that only split below the maximal scale.
    print('Strict-subscale control:', n, hits, 'Fermat midpoint tests:', 529)
    cross_control(args.check)


if __name__ == '__main__':
    main()
