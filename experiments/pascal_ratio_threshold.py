"""Check the first normalized Pascal bit and weighted ratio corrections on bounded prime pairs."""
from collections import Counter
from math import comb, gcd, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def oriented_exception(n, a, b):
    """Use one weighted midpoint and its displacement. Check the oriented factor product."""
    w = isqrt(4 * a * b * n - 1) + 1
    d = isqrt(w * w - 4 * a * b * n)
    x, y = (w - d) // (2 * a), (w + d) // (2 * b)
    return 1 < x < y and x * y == n and b * y == a * x + d and a * d < 3 * a * b + 2 * b * b


def three_halves_exception(n):
    """At slope 3/2, only three possible displacements need testing after one square root."""
    w = isqrt(24 * n - 1) + 1
    delta = w * w - 24 * n
    for d in (1, 5, 7):
        if delta == d * d:
            x, y = (w - d) // 6, (w + d) // 4
            if 1 < x < y and x * y == n and 2 * y == 3 * x + d:
                return d
    return None


def census():
    counts = Counter()
    histogram = Counter()
    examples = {}
    primes = [n for n in range(3, 255, 2) if prime(n)]
    for p in (prime_value for prime_value in primes if prime_value <= 127):
        for q in (prime_value for prime_value in primes if p < prime_value < 2 * p):
            n = p * q
            s = isqrt(n)
            c = comb(n - 1, 2 * s) % n
            delta = (s + 1) ** 2 - n
            assert (2 * c >= n) == (delta not in (1, 4))
            counts["balanced rows"] += 1
            counts["first normalized bit zero"] += (2 * c < n)
            for b in range(1, isqrt(s // 14) + 1):
                for a in range(b, 2 * b + 1):
                    if gcd(a, b) != 1:
                        continue
                    test = 2 * b * c >= a * n
                    ratio = b * q >= a * p
                    surprise = ratio != test
                    assert surprise == oriented_exception(n, a, b)
                    assert test == (a * (b * q - a * p) >= 3 * a * b + 2 * b * b)
                    counts["eligible rational comparisons"] += 1
                    if (a, b) == (3, 2):
                        counts["three-halves rows"] += 1
                        d = three_halves_exception(n)
                        assert d == (2 * q - 3 * p if surprise else None)
                        w = isqrt(24 * n - 1) + 1
                        if w * w - 24 * n in (1, 25, 49) and not surprise:
                            counts["three-halves unsigned false positives"] += 1
                        if surprise:
                            histogram[d] += 1
                            examples.setdefault(d, (p, q, n, c))
    assert set(histogram) == {1, 5, 7}
    for key, total in counts.items():
        print(f"{key}: {total}")
    for d in sorted(histogram):
        p, q, n, c = examples[d]
        print(f"d={d}: {histogram[d]} rows, first p={p}, q={q}, N={n}, C={c}")


if __name__ == "__main__":
    census()
