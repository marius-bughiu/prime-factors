"""Cross two shifted signed groups of a product. The search receives only n."""

from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path

from experiments.signed_carry_intervals import fold
from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through, render_certificate, verify_file


ROOT = Path(__file__).resolve().parents[1]
STRIDES = range(2, 17)


def split(n, *, check_mixed=False):
    if n < 3 or n % 2 == 0:
        raise ValueError("expected an odd positive product")
    word = signed_digits(n)
    work = Counter(digits=len(word), products=0)
    width = (n.bit_length() + 1) // 2
    for d in STRIDES:
        groups = fold(word, d)
        work["digit_additions"] += len(word)
        work["strides"] += 1
        lanes = []
        for r, value in enumerate(groups):
            if r and value:
                scale = abs(value) & -abs(value)
                odd = abs(value) >> (scale.bit_length() - 1)
                lanes.append((r, odd, scale if value > 0 else -scale))
        for (r, b, step_p), (t, a, step_q) in combinations(lanes, 2):
            work["group_pairs"] += 1
            mixed = (r + t) % d
            if check_mixed:
                if mixed in (0, r, t):
                    continue
                work["mixed_term_checks"] += 1
                if groups[mixed] != step_p * step_q:
                    continue
            p, q = a + step_p, b + step_q
            if min(p, q) <= 1 or p.bit_length() != width or q.bit_length() != width:
                continue
            work["products"] += 1
            if p * q == n:
                return tuple(sorted((p, q))), (d, r, t), work
    return None, None, work


def interval_hit_at_any_stride(p, q):
    """Use known factors only for an exhaustive post-recovery comparison.

    Prefixes at the starts of nonempty groups represent complementary pairs
    of proper cyclic intervals. A repeated prefix modulo a prime flags a pair
    to test. No repetition means every such interval fails at that stride.
    """
    n = p * q
    word = signed_digits(n)
    cuts = 0
    for d in range(1, word[-1][0] + 2):
        groups = fold(word, d)
        seen = {p: {}, q: {}}
        prefix = 0
        for value in groups:
            if not value:
                continue
            cuts += 1
            for factor, table in seen.items():
                key = prefix % factor
                if key in table:
                    if 1 < gcd(prefix - table[key], n) < n:
                        return True, cuts
                else:
                    table[key] = prefix
            prefix += value
    return False, cuts


def classifier(p, q, d):
    """Check the promised four-term decomposition after recovery."""
    ex = []
    regular = []
    for z in (p, q):
        word = signed_digits(z)
        outside = [(i, s) for i, s in word if i % d]
        if len(outside) != 1:
            return False
        i, s = outside[0]
        ex.append((i, s))
        regular.append(z - (s << i))
    (u, a), (v, b) = ex
    r, t = u % d, v % d
    if len({0, r, t}) != 3 or min(regular) <= 0:
        return False
    A, B = regular
    groups = fold(signed_digits(p * q), d)
    return (groups[r], groups[t]) == (a * (B << u), b * (A << v))


def census():
    counts = Counter()
    samples = []
    primes = primes_through(1023)
    for width in range(4, 11):
        cohort = [p for p in primes if p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            if (p * q).bit_length() != 2 * width:
                continue
            counts["eligible"] += 1
            hit, lane, _ = split(p * q)
            if hit is None:
                continue
            assert hit == (p, q)
            counts["split"] += 1
            if classifier(p, q, lane[0]):
                counts["explained_at_first_hit"] += 1
            if all(gcd(*(i for i, _ in signed_digits(x))) == 1 for x in (p, q)):
                counts["neither_grid"] += 1
            if not interval_hit_at_any_stride(p, q)[0]:
                counts["all_intervals_miss"] += 1
                if len(samples) < 3:
                    samples.append((p * q, p, q, lane))
    return counts, samples


def receipts():
    fixtures = json.loads((ROOT / "benchmarks/crossed-signed-groups.json").read_text())
    for test in fixtures:
        n = int(test["n"])
        pair, lane, counts = split(n)
        assert tuple(map(str, pair)) == tuple(test["factors"])
        assert tuple(test["lane"]) == lane and counts == Counter(test["operations"])
        assert classifier(*pair, lane[0])
        mixed, _, _ = split(n, check_mixed=True)
        assert (mixed == pair) == test["separate_mixed_term_splits"]
        assert all(gcd(*(i for i, _ in signed_digits(x))) == 1 for x in pair)
        # Check the regular part independently before comparing with the public word.
        construction = test["construction"]
        grid = construction["grid"]
        exceptions = {}
        for prime in pair:
            (i, sign), = [(j, s) for j, s in signed_digits(prime) if j % grid]
            exceptions[(i, sign)] = prime - (sign << i)
        first, second = map(tuple, construction["exceptions"])
        a, b = exceptions[first], exceptions[second]
        u, sp = first
        v, sq = second
        regular = signed_digits(a*b + ((sp*sq) << (u+v)))
        assert sorted({i % grid for i, _ in regular}) == construction["regular_offsets"]
        shifted_b = [(i+u, sp*sign) for i, sign in signed_digits(b)]
        shifted_a = [(i+v, sq*sign) for i, sign in signed_digits(a)]
        assert sorted(regular + shifted_b + shifted_a) == signed_digits(n)
        digits = signed_digits(n)
        assert all(gcd(n, s) in (1, n) for d in range(1, digits[-1][0] + 2)
                   for s in fold(digits, d) if s)
        hit, cuts = interval_hit_at_any_stride(*pair)
        assert hit == test["interval_hit_at_any_stride"] and cuts == test["occupied_prefixes"]
        proof = ROOT / "build/site/proofs" / (test["id"] + ".lean")
        proof.parent.mkdir(parents=True, exist_ok=True)
        proof.write_text(render_certificate(n, list(pair)))
        verify_file(proof)
        print(test["id"], "lane", lane, "work", dict(counts), "prefixes verified", cuts)


if __name__ == "__main__":
    counts, examples = census()
    assert counts == dict(eligible=2472, split=19, explained_at_first_hit=19,
                          all_intervals_miss=7, neither_grid=4)
    print("Census:", dict(counts), "examples", examples)
    receipts()
