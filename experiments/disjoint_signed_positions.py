"""Read disjoint interior signed binary positions from the product residual."""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path

from experiments.signed_trinomial_factors import centers, signed_digits


def search(n, interior_cap):
    if n < 9 or n % 2 == 0 or interior_cap < 0:
        raise ValueError("The search takes an odd integer of at least nine and a nonnegative digit cap")
    h = (n.bit_length()+1)//2
    low, high = 1 << (h-1), 1 << h
    counts = Counter()
    tried = set()

    def trial(value):
        if value in tried or not low <= value < high:
            return None
        tried.add(value)
        counts["divisions"] += 1
        partner, remainder = divmod(n, value)
        if remainder == 0 and low <= partner < high:
            return tuple(sorted((value, partner)))
        return None

    for (a, s, d), (b, t, f) in combinations_with_replacement(centers(h), 2):
        if (d*f-n) % 4:
            continue
        top_x = h-1 if s == 1 else h
        top_y = h-1 if t == 1 else h
        counts["center_pairs"] += 1
        # Each entry records two partial factors, digit counts, and each last exponent.
        stack = [(a, b, 0, 0, 0, 0)]
        while stack:
            x, y, nx, ny, last_x, last_y = stack.pop()
            counts["states"] += 1
            if nx == interior_cap or ny == interior_cap:
                pair = trial(x) if nx == interior_cap else None
                if pair is None and ny == interior_cap:
                    pair = trial(y)
                if pair:
                    return pair, counts
                continue
            counts["residual_products"] += 1
            residual = abs(n-x*y)
            if residual == 0:
                if low <= x < high and low <= y < high:
                    return tuple(sorted((x, y))), counts
                continue
            power = residual & -residual
            exp = power.bit_length()-1
            if exp <= max(last_x, last_y):
                continue
            if last_x+2 <= exp <= top_x-2:
                stack.append((x+power,y,nx+1,ny,exp,last_y))
                stack.append((x-power,y,nx+1,ny,exp,last_y))
            if last_y+2 <= exp <= top_y-2:
                stack.append((x,y+power,nx,ny+1,last_x,exp))
                stack.append((x,y-power,nx,ny+1,last_x,exp))
    return None, counts


def census():
    from scripts.factor import primes_through
    primes = primes_through((1 << 13)-1)
    results = Counter()
    negative = None
    for h in range(5, 14):
        rows = [(p, {i for i, _ in signed_digits(p)[1:-1]})
                for p in primes if p.bit_length() == h and len(signed_digits(p)) == 4]
        for (p, xp), (q, yp) in combinations_with_replacement(rows, 2):
            pair, _ = search(p*q, 2)
            if pair and pair != (p, q):
                raise ValueError("Wrong finite factorization")
            if xp.isdisjoint(yp):
                assert pair
                results["disjoint"] += 1
            else:
                results["overlap"] += 1
                if pair:
                    results["overlap_split"] += 1
                elif negative is None and p != q:
                    negative = p, q
    print("Census:", dict(results), "first distinct missed pair:", negative)
    return results, negative


def certify_controls():
    import json
    from scripts.factor import render_certificate, verify_file

    root = Path(__file__).resolve().parents[1]
    fixtures = json.loads((root/"benchmarks/disjoint-signed-positions.json").read_text())
    out = root/"build/site/proofs"
    out.mkdir(parents=True, exist_ok=True)
    found = []
    for row in fixtures:
        n = int(row["n"])
        pair, work = search(n, row["interior_cap"])
        assert pair and list(pair) == [int(p) for p in row["factors"]]
        support = [{e for e, _ in signed_digits(p)[1:-1]} for p in pair]
        assert support[0].isdisjoint(support[1]) and all(len(s) == row["interior_cap"] for s in support)
        assert work == Counter(row["operations"])
        cert = out/(row["id"]+".lean")
        cert.write_text(render_certificate(n, list(pair)))
        verify_file(cert)
        print(row["id"], work, "verified")
        found.append(n)
    assert len(set(found)) == len(found) == 2 and gcd(*found) == 1


if __name__ == "__main__":
    census()
    certify_controls()
