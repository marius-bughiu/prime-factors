"""Recover equal-width odd factors with up to four nonadjacent signed binary digits each.

The search takes only the product. A common lowest missing position may cancel
in the residual. Guess it once, then resolve the last terms algebraically.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path

from experiments.signed_trinomial_factors import centers, signed_digits


def search(n):
    """Return one verified equal-width split and the work spent looking for it.

    A pair of centers starts at most five branching states along paths with
    unequal minima. Each state tries up to four signs at each possible tied
    position. Its children have at most one missing digit per side.
    """
    if n < 9 or n % 2 == 0:
        raise ValueError("Expected an odd product of at least nine")
    h = (n.bit_length()+1)//2
    low, high = 1 << (h-1), 1 << h
    # The partner is at most 2^h-1. Folding the two h-bit blocks gives the
    # ceiling of n/(2^h-1) by shifts, since their sum is at most 2*(2^h-1).
    upper = high-1
    head, tail = n >> h, n & upper
    low = max(low, head+1+int(head+tail>upper))
    tried, root_keys, pending = set(), set(), []
    counts = Counter()

    def trial(value):
        if not low <= value < high or value in tried:
            return None
        tried.add(value)
        counts["divisions"] += 1
        partner, rem = divmod(n, value)
        if rem == 0 and low <= partner < high:
            return tuple(sorted((value, partner)))
        return None

    def residual_exponent(a, b):
        counts["residual_products"] += 1
        diff = abs(n-a*b)
        return (diff & -diff).bit_length()-1 if diff else None

    def from_sum_or_difference(value, is_sum):
        if (is_sum and not 2*low <= value <= 2*upper) or (not is_sum and value > upper-low):
            return None
        key = is_sum, value
        if key in root_keys:
            return None
        root_keys.add(key)
        counts["discriminants"] += 1
        delta = value*value-4*n if is_sum else value*value+4*n
        if delta < 0:
            return None
        counts["square_roots"] += 1
        root = isqrt(delta)
        if root*root != delta:
            return None
        total, gap = (value, root) if is_sum else (root, value)
        p, q = (total-gap)//2, (total+gap)//2
        if low <= p <= q < high:
            counts["product_checks"] += 1
            if p*q == n:
                return p, q
        return None

    def reachable(center, top, digits, previous):
        room = 0
        for position in range(top-2, top-2-2*digits, -2):
            if position < previous+2:
                break
            room += 1 << position
        return center+room >= low and center-room <= upper

    def state(a, b, nx, ny, last_x, last_y, from_tie=False):
        counts["states"] += 1
        if from_tie and not (reachable(a, top_x, nx, last_x) and reachable(b, top_y, ny, last_y)):
            counts["range_prunes"] += 1
            return None
        # Fewer than four digits is allowed, so either current center may be complete.
        pair = trial(a) or trial(b)
        if pair or not nx or not ny:
            return pair
        e = residual_exponent(a, b)
        if nx == ny == 1:
            if e is not None:
                step = 1 << e
                for center, previous, top in ((a, last_x, top_x), (b, last_y, top_y)):
                    if previous+2 <= e <= top-2 and e > max(last_x, last_y):
                        pair = trial(center-step) or trial(center+step)
                        if pair:
                            return pair
            # Equal amplitudes cancel out of the signed sum or signed difference.
            return from_sum_or_difference(abs(a-b), False) or from_sum_or_difference(a+b, True)

        if e is not None and e > max(last_x, last_y):
            step = 1 << e
            for sign in (-1, 1):
                if last_x+2 <= e <= top_x-2:
                    pair = state(a+sign*step, b, nx-1, ny, e, last_y)
                    if pair:
                        return pair
                if last_y+2 <= e <= top_y-2:
                    pair = state(a, b+sign*step, nx, ny-1, last_x, e)
                    if pair:
                        return pair

        # A true common minimum i makes the residual divisible by 2^(i+1).
        # After consuming it each side has at most one remaining digit.
        start = max(last_x, last_y)+2
        stop = min(top_x-2, top_y-2, h if e is None else e-1)
        if start<=stop and reachable(a, top_x, nx, last_x) and reachable(b, top_y, ny, last_y):
            pending.append((a, b, nx, ny, top_x, top_y, start, stop))
        return None

    for (a, sa, da), (b, sb, db) in combinations_with_replacement(centers(h), 2):
        if h >= 3 and (da*db-n)%4:
            continue
        top_x = h-1 if sa == 1 else h
        top_y = h-1 if sb == 1 else h
        counts["center_pairs"] += 1
        pair = state(a, b, 2, 2, 0, 0)
        if pair:
            return pair, counts
    # Finish every constant-size unequal path before opening the linear windows.
    # When the two first signed terms add to 2 modulo 4 after
    # normalization, their exponent is exactly one below the valuation.
    # Check that endpoint in every pending window before scanning its interior.
    for endpoints in (True, False):
        for a, b, nx, ny, top_x, top_y, start, stop in pending:
            positions = (stop,) if endpoints else range(start, stop)
            for i in positions:
                counts["common_positions"] += 1
                if not endpoints:
                    counts["interior_guesses"] += 1
                step = 1 << i
                for xsign in (-1, 1):
                    for ysign in (-1, 1):
                        pair = state(a+xsign*step, b+ysign*step, nx-1, ny-1, i, i, from_tie=True)
                        if pair:
                            return pair, counts
    return None, counts


def census():
    from scripts.factor import primes_through

    primes = primes_through((1 << 14)-1)
    results, maxima = Counter(), Counter()
    for h in range(2, 15):
        eligible = [(p, {i for i, _ in signed_digits(p)[1:-1]})
                    for p in primes if p%2 and p.bit_length()==h and len(signed_digits(p))<=4]
        for (p, x), (q, y) in combinations_with_replacement(eligible, 2):
            pair, work = search(p*q)
            if work["states"] > work["center_pairs"]*(21+20*h):
                raise ValueError(f"{h}-bit search exceeded its state bound")
            if pair != (p, q):
                raise ValueError(f"Missed eligible product {p} * {q}: {pair}")
            results["products"] += 1
            results["overlap"] += bool(x & y)
            results["squares"] += p==q
            if 5 <= h <= 13 and len(x)==len(y)==2:
                results["earlier overlap" if x & y else "earlier disjoint"] += 1
            for name, count in work.items():
                maxima[name] = max(maxima[name], count)
    expected = {"products":9324, "overlap":3347, "squares":356, 
                "earlier disjoint":1873, "earlier overlap":1643}
    if results != expected:
        raise ValueError(f"Incomplete prime-pair census: {results}")
    if search(43*53)[0]!=(43, 53):
        raise ValueError("Lost the overlapping 43 * 53 control")
    integer_pairs = 0
    alternative_splits = 0
    for h in range(2, 10):
        eligible = [v for v in range((1 << (h - 1)) + 1, 1 << h, 2)
                    if len(signed_digits(v)) <= 4]
        for p, q in combinations_with_replacement(eligible, 2):
            pair, _ = search(p * q)
            if pair is None or pair[0] * pair[1] != p * q or any(v.bit_length() != h for v in pair):
                raise ValueError(f"Missed eligible odd integer product {p} * {q}")
            integer_pairs += 1
            alternative_splits += pair != (p, q)
    if (integer_pairs, alternative_splits) != (6226, 137):
        raise ValueError("Incomplete odd-integer census")
    print("Prime-pair census:", dict(results), "operation maxima:", dict(maxima))
    print("Odd integer pairs through width 9:", integer_pairs, "alternative valid splits:", alternative_splits)
    return results


def certify_controls():
    import json
    from scripts.factor import render_certificate, verify_file

    root = Path(__file__).resolve().parents[1]
    fixtures = json.loads((root/"benchmarks/overlapping-signed-positions.json").read_text())
    products = []
    for row in fixtures:
        n = int(row["n"])
        pair, work = search(n)
        if pair is None or list(map(str, pair))!=row["factors"] or work!=Counter(row["operations"]):
            raise ValueError(f"{row['id']}: incorrect factorization or work counts")
        supports = [{i for i, _ in signed_digits(p)[1:-1]} for p in pair]
        if len(supports[0])!=2 or len(supports[1])!=2 or not (supports[0] & supports[1]):
            raise ValueError(f"{row['id']}: expected two four-digit factors with overlapping interiors")
        proof = root/"build/site/proofs"/(row["id"]+".lean")
        proof.parent.mkdir(parents=True, exist_ok=True)
        proof.write_text(render_certificate(n, list(pair)))
        verify_file(proof)
        products.append(n)
        print(row["id"], dict(work), "certified")
    if len(products) != 3 or any(gcd(n, m) != 1 for n, m in combinations(products, 2)):
        raise ValueError("Expected three independent controls")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("number", nargs="?", type=int, help="odd decimal integer to split")
    number = parser.parse_args().number
    if number is None:
        census()
        certify_controls()
    else:
        pair, work = search(number)
        print(" × ".join(map(str, pair)) if pair else "No split found within the signed-four-digit search.")
        print(dict(work))
