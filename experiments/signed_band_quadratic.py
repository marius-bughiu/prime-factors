"""A square test on sums over two distinct bands of public signed binary digits."""
from collections import Counter
import json
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

from experiments.crossed_signed_groups import interval_hit_at_any_stride, split as crossed
from experiments.signed_carry_intervals import fold
from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through, render_certificate, verify_file


ROOT = Path(__file__).resolve().parents[1]


def bands(groups):
    """Maximal cyclic runs of nonempty residue groups, in a fixed order."""
    d = len(groups)
    try:
        start = groups.index(0)
    except ValueError:
        return [(0, d, sum(groups))]
    runs = []
    total = length = 0
    for i in range(1, d + 1):
        r = (start + i) % d
        if groups[r]:
            if length == 0:
                first = r
            total += groups[r]
            length += 1
        elif length:
            runs.append((first, length, total))
            total = length = 0
    return runs


def band_square(n):
    word = signed_digits(n)
    counts = Counter(digits=len(word))
    first_trivial_square = None
    for d in range(2, 33):
        groups = fold(word, d)
        counts["digit_additions"] += len(word)
        for (start, width, s), (other, extent, t) in combinations(bands(groups), 2):
            counts["band_pairs"] += 1
            rest = n - s - t
            D = rest*rest - 4*s*t
            if D < 0:
                continue
            counts["square_roots"] += 1
            root = isqrt(D)
            if root*root != D:
                continue
            assert (rest - root) % 2 == 0
            counts["squares"] += 1
            for sign in (-1, 1):
                k = (rest + sign*root) // 2
                g = gcd(n, k + s)
                counts["gcds"] += 1
                if 1 < g < n:
                    counts["exact_divisions"] += 1
                    return tuple(sorted((g, n//g))), (d, start, width, other, extent), counts, first_trivial_square
            if first_trivial_square is None:
                first_trivial_square = (d, s, t, root)
    return None, None, counts, first_trivial_square


def census():
    counts = Counter()
    witnesses = []
    spurious = None
    primes = primes_through(1023)
    for width in range(4, 11):
        cohort = [p for p in primes if p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            n = p * q
            if n.bit_length() != 2 * width:
                continue
            counts["pairs"] += 1
            pair, lane, work, trivial = band_square(n)
            if trivial and spurious is None:
                spurious = (n, p, q, trivial)
            counts["saturated_before_exit"] += int(trivial is not None)
            if pair is None:
                continue
            assert pair == (p, q)
            counts["split"] += 1
            if crossed(n)[0] is None:
                counts["two_group_reader_misses"] += 1
            if not interval_hit_at_any_stride(p, q)[0]:
                counts["interval_reader_misses"] += 1
                if len(witnesses) < 3 and crossed(n)[0] is None:
                    witnesses.append((n, p, q, lane, dict(work)))
    return counts, witnesses, spurious


def normalized(z):
    return [(e, sign if z > 0 else -sign) for e, sign in signed_digits(abs(z))]


def partitions(n):
    """All ordered assignments to the first group, second group or remainder."""
    pairs = [(0, 0)]
    for exponent, sign in signed_digits(n):
        term = sign << exponent
        pairs = pairs + [(s + term, t) for s, t in pairs] + [(s, t + term) for s, t in pairs]
    return ((s, t) for s, t in pairs if s and t)


def square_readouts(n, s, t):
    discriminant = (n-s-t)**2 - 4*s*t
    if discriminant < 0:
        return None
    root = isqrt(discriminant)
    if root**2 != discriminant:
        return None
    assert (n+s-t+root) % 2 == 0
    return gcd(n, (n+s-t+root)//2), gcd(n, (n+s-t-root)//2)


def exhaustive_controls():
    counts = Counter()
    for n in range(1, 512):
        found = False
        for s, t in partitions(n):
            counts["assignments"] += 1
            pair = square_readouts(n, s, t)
            if pair is None:
                continue
            found = True
            counts["squares"] += 1
            counts["one_whole"] += int(n in pair)
            if all(d == 1 or d == n for d in pair):
                assert n == 3
                counts["exceptional"] += 1
        counts["inputs_with_square"] += int(found)
    assert counts == Counter(assignments=22392, squares=742, one_whole=56,
                             inputs_with_square=171, exceptional=2)
    primes = primes_through(511)
    for width, expected in enumerate([(1, 1), (5, 6), (8, 14), (33, 42), (70, 148), (233, 543)], 4):
        cohort = [p for p in primes if p.bit_length() == width]
        products = [p*q for p, q in combinations(cohort, 2) if (p*q).bit_length() == 2*width]
        hits = sum(any(square_readouts(n, s, t) for s, t in partitions(n)) for n in products)
        assert (hits, len(products)) == expected
    return counts


def verify_fixture():
    row = json.loads((ROOT / "benchmarks/signed-band-quadratic.json").read_text())
    n = int(row["n"])
    pair, lane, work, _ = band_square(n)
    assert list(map(str, pair)) == row["factors"] and list(lane) == row["lane"]
    assert work == Counter(row["operations"])
    assert crossed(n)[0] is None
    interval, cuts = interval_hit_at_any_stride(*pair)
    assert not interval and cuts == row["occupied_prefixes"]
    # Reconstruct the three source words independently from the recovered pair.
    d = row["construction"]["stride"]
    pieces = {}
    for p in pair:
        word = signed_digits(p)
        odd_classes = {e % d for e, _ in word} - {0}
        r, = odd_classes
        a = sum(sign << e for e, sign in word if e % d)
        pieces[r] = (p-a, a)
    (r, (A, a)), (t, (B, b)) = sorted(pieces.items())
    blocks = [normalized(A*B+a*b), normalized(a*B), normalized(b*A)]
    assert sorted(x for block in blocks for x in block) == signed_digits(n)
    assert n.bit_length() == 2048 and all(p.bit_length() == 1024 for p in pair)
    assert sorted(len(signed_digits(p)) for p in pair) == [14, 18]
    assert all(gcd(*(i for i, _ in signed_digits(p))) == 1 for p in pair)
    offsets = [sorted({e%d for e, _ in block}) for block in blocks]
    assert offsets == row["construction"]["normalized_bands"]
    assert min(len(normalized(a)), len(normalized(b))) >= 2
    assert (r,t) == tuple(row["construction"]["exception_residues"])
    proof = ROOT / "build/site/proofs" / (row["id"] + ".lean")
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(render_certificate(n, list(pair)))
    verify_file(proof)
    print(row["id"], "lane", lane, "work", dict(work), "full-width prefixes verified", cuts)


if __name__ == "__main__":
    counts, witnesses, spurious = census()
    assert counts == Counter(pairs=2472, split=54, interval_reader_misses=39,
                             two_group_reader_misses=36, saturated_before_exit=0)
    assert spurious is None
    assert band_square(45901)[:2] == ((197, 233), (13, 8, 1, 12, 6))
    print("Band census:", counts, "examples", witnesses)
    print("Exhaustive assignments:", exhaustive_controls())
    verify_fixture()
