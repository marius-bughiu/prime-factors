"""Check consecutive Fermat discriminants using a carried root and remainder."""
from collections import Counter
import json
from math import isqrt
from pathlib import Path

from experiments.fermat_frontier import jump_size
from experiments.pascal_reading_curve import primes_through


def transition(a, root, excess):
    """Return the next integer root, residual above its square and the branch used."""
    remainder = excess + 2*a
    trial = root + jump_size(root, remainder) + 1
    # Subtract the square increment without squaring the previous root again.
    difference = remainder + 1 - (trial-root)*(trial+root)
    if difference < 0:
        return trial-1, difference + 2*trial - 1, "below"
    if difference < 2*trial + 1:
        return trial, difference, "at"
    target = root*root + remainder + 1
    exact = isqrt(target)
    return exact, target-exact*exact, "fallback"


def window(n, offset, length):
    """Seed one chosen window. A separate integer square root checks every update."""
    s = isqrt(n)
    a = s + offset
    delta = a*a-n
    root = isqrt(delta)
    excess = delta-root*root
    work = Counter()
    for _ in range(length):
        if excess == 0:
            break
        root, excess, branch = transition(a, root, excess)
        work[branch] += 1
        a += 1
        delta = a*a-n
        assert root == isqrt(delta) and excess == delta-root*root
    factors = (a-root, a+root) if excess == 0 else None
    if factors is not None:
        assert factors[0]*factors[1] == n
    return factors, work


def census():
    primes = primes_through(251)
    total = Counter()
    pairs = trials = 0
    for p in primes:
        if p <= 31:
            continue
        width = p.bit_length()
        for q in primes:
            n = p*q
            if not p < q < 2**width or n.bit_length() != 2*width:
                continue
            factors, work = window(n, 1, 2**width)
            assert factors == (p, q)
            count = 1 + sum(work.values())
            assert count == (p+q)//2-isqrt(n)
            if n == 33221:
                assert count == 7 and work == {"below": 4, "at": 2}
                print(n, count, work)
            if n == 34889:
                assert count == 9 and work == {"below": 6, "at": 1, "fallback": 1}
                print(n, count, work)
            total.update(work)
            pairs += 1
            trials += count
    assert (pairs, trials) == (204, 444)
    assert total == {"below": 95, "at": 104, "fallback": 41}
    print(f"{pairs} products, {trials} midpoints, {pairs} seeds, transitions {total}")


def full_width():
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    cases = json.loads(path.read_text())
    n = int(next(case["n"] for case in cases if case["id"] == "sparse-product-positions-2048"))
    assert n.bit_length() == 2048
    for offset, expected in [(1, {"fallback": 256}), (2**206, {"below": 253, "at": 3})]:
        factors, work = window(n, offset, 256)
        assert factors is None and work == expected
        print(f"2,048-bit control at offset {offset}, transitions {work}")


if __name__ == "__main__":
    census()
    full_width()
