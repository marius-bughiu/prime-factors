"""Recover equal-width odd factors promised at most three nonadjacent signed bits.

The factor search reads only the product. The witness generator and census
use known factors after discovery for independent validation.
"""

from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path


def centers(h):
    """Center, middle-bit sign, and units digit for the four possible shapes."""
    return [(base+digit, sign, digit)
            for base, sign in ((1 << (h-1), 1), (1 << h, -1)) for digit in (-1, 1)]


def signed_digits(n):
    digits = []
    position = 0
    while n:
        if n & 1:
            digit = 2-(n % 4)
            digits.append((position, digit))
            n -= digit
        n >>= 1
        position += 1
    return digits


def split(n):
    counts = Counter()
    if n < 9 or n % 2 == 0:
        return None, counts
    h = (n.bit_length()+1)//2
    low, high = 1 << (h-1), 1 << h
    tried = set()

    def trial(value):
        if not low <= value < high or value in tried:
            return None
        tried.add(value)
        counts["divisions"] += 1
        partner, remainder = divmod(n, value)
        if remainder == 0 and low <= partner < high:
            return tuple(sorted((value, partner)))
        return None

    for value in (low+1, high-1):
        pair = trial(value)
        if pair:
            counts["two_terms"] = 1
            return pair, counts
    for (a, s, d), (b, t, f) in combinations_with_replacement(centers(h), 2):
        if (d*f-n) % 4:
            continue
        counts["center_pairs"] += 1
        difference = abs(n-a*b)
        step = difference & -difference
        if step >= 4:
            for candidate in (a+s*step, b+t*step):
                pair = trial(candidate)
                if pair:
                    counts["unequal_scale"] = 1
                    return pair, counts
        # Equal signed shifts fix the factor difference; opposite shifts fix their sum.
        delta = (a-b)**2+4*n if s == t else (a+b)**2-4*n
        if delta < 0:
            continue
        counts["square_roots"] += 1
        root = isqrt(delta)
        if root*root != delta:
            continue
        if s == t:
            p, q = (root-abs(a-b))//2, (root+abs(a-b))//2
        else:
            p, q = (a+b-root)//2, (a+b+root)//2
        counts["product_checks"] += 1
        if low <= p <= q < high and p*q == n:
            counts["equal_scale"] = 1
            return (p, q), counts
    return None, counts


def census():
    from scripts.factor import primes_through
    primes = primes_through((1 << 14)-1)
    summary = Counter()
    largest = Counter()
    examples = {}
    for h in range(4, 15):
        eligible = [p for p in primes if p.bit_length() == h and len(signed_digits(p)) <= 3]
        for p, q in combinations_with_replacement(eligible, 2):
            pair, counts = split(p*q)
            assert pair == (p, q)
            summary["products"] += 1
            for label in ("two_terms", "unequal_scale", "equal_scale"):
                if counts[label]:
                    summary[label] += 1
                    if p != q:
                        examples.setdefault(label, (p, q))
            for key, value in counts.items():
                largest[key] = max(largest[key], value)
            assert counts["divisions"] <= 14 and counts["square_roots"] <= 6
    print("Census:", dict(summary), "maxima:", dict(largest), "distinct examples:", examples)
    assert tuple(summary[k] for k in ("products","equal_scale","two_terms","unequal_scale")) == (380,104,35,241)


def certify_controls():
    import json
    from scripts.factor import render_certificate, verify_file

    root = Path(__file__).resolve().parents[1]
    fixtures = json.loads((root/"benchmarks/signed-trinomial-products.json").read_text())
    proofs = root/"build/site/proofs"
    proofs.mkdir(parents=True, exist_ok=True)
    numbers = []
    for row in fixtures:
        n = int(row["n"])
        pair, work = split(n)
        assert pair and list(pair) == [int(p) for p in row["factors"]]
        assert work[row["path"]] == 1
        assert all(work[k] == row[k] for k in ("divisions","square_roots"))
        for p in pair:
            assert len(signed_digits(p)) == 3
        proof = proofs/(row["id"]+".lean")
        proof.write_text(render_certificate(n, list(pair)))
        verify_file(proof)
        numbers.append(n)
        print(f'{row["id"]}: {work["divisions"]} divisions, {work["square_roots"]} square roots; primes certified.')
    assert len(set(numbers)) == len(numbers) == 4
    from math import gcd
    assert gcd(numbers[0], numbers[1]) == 1


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("number", nargs="?", type=int, help="odd decimal integer to split")
    args = parser.parse_args()
    if args.number is None:
        census()
        certify_controls()
    else:
        factors, work = split(args.number)
        print(" × ".join(map(str, factors)) if factors else "No split found within the signed-trinomial search.")
        print(f'{work["divisions"]} divisions, {work["square_roots"]} square roots.')
