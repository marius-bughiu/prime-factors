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


def window(n, offset, length, *, skip_early=True):
    """Seed one chosen window. A separate integer square root checks every update."""
    s = isqrt(n)
    # FermatEarly.dyadic covers j >= 2. At exactly 2,048 bits the
    # power-of-two cap also guarantees fallback on the first transition.
    first = 1 if n.bit_length() == 2048 else 2
    last = 1 << max(0, (s.bit_length()-1-23)//5)
    a = s + offset
    delta = a*a-n
    root = isqrt(delta)
    excess = delta-root*root
    work = Counter()
    for j in range(offset, offset+length):
        if excess == 0:
            break
        if skip_early and first <= j <= last:
            target = delta + 2*a + 1
            root = isqrt(target)
            excess = target-root*root
            branch = "direct"
        else:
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


def early_examples():
    # A forced fallback can still be the step that finds both primes.
    n = 1_000_140_020_000_980_091
    factors = (1_000_000_007, 1_000_140_013)
    assert window(n, 1, 100, skip_early=False) == (factors, {"fallback": 2})
    assert window(n, 1, 100) == (factors, {"fallback": 1, "direct": 1})
    print(f"{n} splits at midpoint {isqrt(n)+3} into {factors}")

    # At other widths the first transition can succeed, even for large s.
    counterexample = (2**31-1)**2-2
    assert window(counterexample, 1, 1) == (None, {"at": 1})


def full_width():
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    cases = json.loads(path.read_text())
    n = int(next(case["n"] for case in cases if case["id"] == "sparse-product-positions-2048"))
    assert n.bit_length() == 2048
    late = {"below": 253, "at": 3}
    for offset, length, original, guarded in [
        (1, 256, {"fallback": 256}, {"direct": 256}),
        (2**200, 1, {"fallback": 1}, {"direct": 1}),
        (2**206, 256, late, late),
    ]:
        before = window(n, offset, length, skip_early=False)
        after = window(n, offset, length)
        assert before == (None, original) and after == (None, guarded)
        print(f"2,048-bit control at offset {offset}, before {before[1]}, after {after[1]}")


if __name__ == "__main__":
    census()
    early_examples()
    full_width()
