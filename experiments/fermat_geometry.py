"""Generate eligible Fermat midpoints and compare certified larger-factor cutoffs."""
from collections import Counter
import json
from math import gcd, isqrt
from pathlib import Path

from experiments.pascal_reading_curve import primes_through


SQUARES_16 = frozenset(i*i % 16 for i in range(8))
SQUARES_9 = frozenset(i*i % 9 for i in range(9))


def seeds(n, s):
    """Positive offsets from s in the first period. Every later period adds 72."""
    assert gcd(n, 6) == 1
    first = [a for a in range(8) if (a*a-n) % 16 in SQUARES_16]
    second = [b for b in range(9) if (b*b-n) % 9 in SQUARES_9]
    assert len(first) == 2 and len(second) in (2, 3)
    # 9 is one mod 8 and zero mod 9. 64 has the opposite residues.
    return sorted(1+(9*a+64*b-s-1) % 72 for a in first for b in second)


def schedules(n, s):
    parity = (n+1)//2 % 2
    return ((1, [1]), (2, [1+(parity-s-1) % 2]), (72, seeds(n, s)))


def scan(n, s, schedule, length):
    """Return the first split and the number of discriminant roots actually used."""
    stride, starts = schedule
    roots = 0
    for base in range(0, length, stride):
        for start in starts:
            j = base+start
            if j > length:
                return None, roots
            h = s+j
            delta = h*h-n
            d = isqrt(delta)
            roots += 1
            if d*d == delta:
                assert (h-d)*(h+d) == n
                return (h-d, h+d), roots
    return None, roots


def check_tables():
    """Independent enumeration of discriminant squares for each possible phase."""
    squares = {i*i % 144 for i in range(144)}
    counts = Counter()
    for n in range(144):
        if gcd(n, 6) != 1:
            continue
        for s in range(72):
            direct = [j for j in range(1, 73) if ((s+j)**2-n) % 144 in squares]
            assert seeds(n, s) == direct
            counts[len(direct)] += 1
    assert counts == {4: 1728, 6: 1728}
    print("All 48 product classes and 72 starting phases:", counts)


def compare(n, bits):
    s = isqrt(n)
    upper = 2**bits-1
    length = (upper+n//upper)//2-s
    return [scan(n, s, schedule, length) for schedule in schedules(n, s)]


def bounded():
    primes = primes_through(251)
    total = [0, 0, 0]
    pairs = first = 0
    for p in primes:
        for q in primes:
            n = p*q
            bits = p.bit_length()
            if not (31 < p < q < 2**bits and n.bit_length() == 2*bits):
                continue
            results = compare(n, bits)
            assert all(pair == (p, q) for pair, _ in results)
            counts = [count for _, count in results]
            assert counts[0] == (p+q)//2-isqrt(n)
            assert counts[1] == (counts[0]+1)//2
            total = [x+y for x, y in zip(total, counts)]
            first += counts[2] == 1
            pairs += 1
    assert (pairs, total, first) == (204, [444, 297, 206], 202)
    print(f"{pairs} products, roots (ordinary, parity, filtered) {total}, first filtered hits {first}")

    n = 2_551_993
    s = isqrt(n)
    assert (s, seeds(n, s)) == (1597, [46, 54, 64, 72])
    assert compare(n, 11) == [((1259, 2027), count) for count in (46, 23, 1)]
    print(n, "seeds", seeds(n, s), "searches", compare(n, 11))
    # A hit beyond one whole period checks wraparound.
    assert compare(2_102_209, 11) == [((1031, 2039), count) for count in (86, 43, 5)]


def discarded(n, s, length):
    """Number of integers above s excluded after length misses. One more root."""
    h = s+length+1
    end = h+isqrt(h*h-n-1)
    assert end**2+n < 2*h*end and (end+1)**2+n >= 2*h*(end+1)
    return end-s


def full_width():
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    cases = json.loads(path.read_text())
    n = int(next(case["n"] for case in cases if case["id"] == "sparse-product-positions-2048"))
    s = isqrt(n)
    assert n.bit_length() == 2048
    ordinary, parity, filtered = schedules(n, s)
    assert filtered == (72, [11, 25, 43, 65])
    print("2,048-bit control, stride and seeds", filtered)
    counts = []
    for schedule, length, roots in [
        (ordinary, 252, 252),
        (parity, 504, 252),
        (filtered, 3024, 168),
        (filtered, 4536, 252),
    ]:
        assert scan(n, s, schedule, length) == (None, roots)
        removed = discarded(n, s, length)
        counts.append(removed)
        available = 2**1024-1-s
        assert (available-removed).bit_length() == 1022
        print(f"{length} positions, {roots} roots, excluded {removed.bit_length()}-bit count, "
              f"{removed/counts[0]:.10f} times ordinary, fraction {removed/available:.12e}")
    assert counts[2] > 3*counts[0] and counts[2] > 2*counts[1]
    assert counts[3] > 4*counts[0]
    # Reference only, independent of the four searches and their operation counts.
    assert scan(n, s, ordinary, 4536) == (None, 4536)


if __name__ == "__main__":
    check_tables()
    bounded()
    full_width()
