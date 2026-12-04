"""Read factors from residue classes of public nonadjacent signed binary digits.

The fixed menu uses exponent moduli 2 through 16. The hypothesis concerning
hidden factors is checked separately, after each synthetic factorization.
"""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import json

from experiments.signed_trinomial_factors import signed_digits

MODULI = tuple(range(2, 17))
ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "benchmarks/signed-digit-residue-read.json"


def slice_values(digits, d):
    sums = [0] * d
    for exponent, signed_power in digits:
        sums[exponent % d] += signed_power
    return sums


def odd_slices(n, work):
    if n < 3 or n % 2 == 0:
        raise ValueError("Expected an odd positive integer of at least three")
    weighted = [(e, sign << e) for e, sign in signed_digits(n)]
    work["digits"] = len(weighted)
    for d in MODULI:
        sums = slice_values(weighted, d)
        work["digit_additions"] += len(weighted)
        for r, value in enumerate(sums):
            work["slices"] += 1
            if value:
                magnitude = abs(value)
                odd = magnitude >> ((magnitude & -magnitude).bit_length() - 1)
                if odd != 1 and odd != n:
                    yield d, r, value, odd


def scan(n, exhaustive=False):
    """Use only the integer. Equal odd parts have the same gcd at every stride."""
    work, seen, hits = Counter(), {}, []
    for d, r, value, odd in odd_slices(n, work):
        if odd not in seen:
            seen[odd] = gcd(n, odd)
            work["gcds"] += 1
        factor = seen[odd]
        if 1 < factor < n:
            hits.append((d, r, value, odd, factor))
            if not exhaustive:
                break
    return hits, work


def scan_direct(n):
    """A signed single-term copy has the factor's own width after stripping twos."""
    width = (n.bit_length() + 1) // 2
    work, seen = Counter(), set()
    for _, _, _, odd in odd_slices(n, work):
        if odd.bit_length() != width or odd in seen:
            continue
        seen.add(odd)
        work["divisions"] += 1
        partner, remainder = divmod(n, odd)
        if remainder == 0 and partner.bit_length() == width:
            return tuple(sorted((odd, partner))), work
    return None, work


def structural(p, q, d, r, value):
    """Test the on-grid and isolated-term explanation in both orientations."""
    for grid, other in ((p, q), (q, p)):
        if any(e % d for e, _ in signed_digits(grid)):
            continue
        selected = [(e, s) for e, s in signed_digits(other) if e % d == r]
        if len(selected) == 1:
            e, sign = selected[0]
            if grid * (sign << e) == value:
                return True
    return False


def classify(p, q):
    hits, _ = scan(p * q, exhaustive=True)
    stats = Counter(products=1)
    if hits:
        stats["proper gcd"] = 1
        stats["direct odd part"] = int(any(odd == factor for _, _, _, odd, factor in hits))
        stats["protected singleton"] = int(any(structural(p, q, d, r, value)
                                               for d, r, value, _, _ in hits))
        stats["dyadic stride"] = int(any(d in (2, 4, 8, 16) for d, *_ in hits))
    if p.bit_length() == q.bit_length():
        direct, _ = scan_direct(p*q)
        if bool(direct) != bool(stats["direct odd part"]):
            raise ValueError(f"{p*q}: direct search and exhaustive classification disagree")
    return stats


def census():
    from scripts.factor import primes_through

    primes = primes_through((1 << 14) - 1)
    sparse, unrestricted = Counter(), Counter()
    for h in range(2, 15):
        group = [p for p in primes if p % 2 and p.bit_length() == h]
        eligible = [p for p in group if len(signed_digits(p)) <= 4]
        for p, q in combinations_with_replacement(eligible, 2):
            sparse.update(classify(p, q))
        if 8 <= h <= 10:
            for p, q in combinations_with_replacement(group, 2):
                unrestricted.update(classify(p, q))
    if sparse != {"products": 9324, "proper gcd": 292, "direct odd part": 203,
                  "protected singleton": 193, "dyadic stride": 140}:
        raise ValueError(f"Unexpected sparse-cohort counts: {sparse}")
    if unrestricted != {"products": 4072, "proper gcd": 140, "direct odd part": 62,
                        "protected singleton": 55, "dyadic stride": 65}:
        raise ValueError(f"Unexpected unrestricted-cohort counts: {unrestricted}")
    print("Signed weight at most four, equal widths 2–14:", dict(sparse))
    print("All odd prime pairs, equal widths 8–10:", dict(unrestricted))
    return sparse, unrestricted


def archive():
    # Project benchmark lists can repeat products under different methods.
    # This optional comparison is outside the pinned receipt.
    def objects(value):
        if isinstance(value, dict):
            yield value
            children = value.values()
        elif isinstance(value, list):
            children = value
        else:
            return
        for child in children:
            yield from objects(child)

    numbers, examples = set(), set()
    for path in sorted((ROOT / "benchmarks").glob("*.json")):
        if path == FIXTURES:
            continue
        for row in objects(json.loads(path.read_text())):
            if not str(row.get("n", "")).isdigit():
                continue
            n = int(row["n"])
            if n < 3 or n % 2 == 0:
                continue
            numbers.add(n)
            factors = row.get("factors")
            if not isinstance(factors, list) or len(factors) != 2 or not all(str(x).isdigit() for x in factors):
                continue
            p, q = sorted(map(int, factors))
            if p > 1 and p*q == n:
                examples.add((p, q))
    totals, large = Counter(), Counter()
    for n in numbers:
        hits, _ = scan(n, exhaustive=True)
        row = Counter(products=1)
        if hits:
            row["proper gcd"] = 1
            row["direct odd part"] = int(any(odd == factor for _, _, _, odd, factor in hits))
        totals.update(row)
        if n.bit_length() == 2048:
            large.update(row)
    print("All existing numeric odd benchmark inputs, including nested records:", dict(totals))
    print("Of these, 2,048-bit inputs:", dict(large))
    pair_totals = Counter()
    for p, q in sorted(examples):
        pair_totals.update(classify(p, q))
    print("Existing inputs with a complete two-factor label:", dict(pair_totals))


def controls():
    from scripts.factor import render_certificate, verify_file

    # One exceptional digit need not survive normalization on its class.
    x, y = 239, 191
    assert signed_digits(x) == [(0, -1), (4, -1), (8, 1)]
    assert signed_digits(y) == [(0, -1), (6, -1), (8, 1)]
    actual = slice_values([(i, s << i) for i, s in signed_digits(x*y)], 4)[2]
    assert actual == -16320 and actual != -(x << 6) and gcd(x*y, actual) == 1
    for row in json.loads(FIXTURES.read_text()):
        n = int(row["n"])
        hits, work = scan(n)
        if not hits:
            raise ValueError(f"{row['id']}: no factor")
        d, r, value, odd, factor = hits[0]
        pair = sorted((factor, n // factor))
        if list(map(str, pair)) != row["factors"] or work != Counter(row["operations"]):
            raise ValueError(f"{row['id']}: different factors or search costs")
        # These are validations of the returned factors, never search inputs.
        if (d, r) != tuple(row["lane"]) or odd != factor or value != -(factor << row["shift"]):
            raise ValueError(f"{row['id']}: unexpected first exposure")
        direct, direct_work = scan_direct(n)
        if list(direct or ()) != pair or direct_work != Counter(row["direct_operations"]):
            raise ValueError("Unexpected width-filtered readout or trial-division count")
        other = n // factor
        xs, ys, public = map(signed_digits, (factor, other, n))
        single = [(i, s) for i, s in ys if i % d]
        if any(i % d for i, _ in xs) or single != [(row["shift"], -1)]:
            raise ValueError("The chosen factors lack the stated grid and exceptional digit")
        regular = signed_digits(factor * (other + (1 << row["shift"])))
        shifted = [(i + row["shift"], -s) for i, s in xs]
        if any(i % d == r for i, _ in regular) or sorted(regular + shifted) != public:
            raise ValueError("The independently normalized regular part does not certify the slice")
        regular_coefficients = Counter()
        for i, sign in xs:
            for j, other_sign in ys:
                if j % d == 0:
                    regular_coefficients[(i+j)//d] += sign * other_sign
        offsets = {i % d for i, _ in regular}
        if (max(map(abs, regular_coefficients.values())), sorted(offsets)) != (
                row["largest_regular_coefficient"], row["regular_offsets"]):
            raise ValueError("Unexpected regular-grid coefficient heights")
        if len(xs) * len(ys) == len(public):
            raise ValueError("Expected a genuine normalization change")
        proof = ROOT / "build/site/proofs" / (row["id"] + ".lean")
        proof.parent.mkdir(parents=True, exist_ok=True)
        proof.write_text(render_certificate(n, pair))
        verify_file(proof)
        print(row["id"], (d, r), "signed weights", (len(xs), len(ys)),
              "raw/public digits", (len(xs) * len(ys), len(public)), dict(work),
              "direct", dict(direct_work), "certified")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true", help="also review existing repository benchmark pairs")
    parser.add_argument("number", nargs="?", type=int, help="odd decimal integer to inspect")
    args = parser.parse_args()
    if args.number is not None:
        hits, work = scan(args.number)
        print(sorted((hits[0][-1], args.number // hits[0][-1])) if hits else "No proper gcd in this menu.")
        print(dict(work))
    else:
        census()
        controls()
        if args.archive:
            archive()
