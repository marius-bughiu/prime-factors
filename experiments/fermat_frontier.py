"""Compare product-only cutoffs after failed Fermat trials in a known-width interval."""
from dataclasses import dataclass
import json
from math import gcd, isqrt
from pathlib import Path

from experiments.pascal_interval_histogram import histograms_between, signed_products
from experiments.pascal_reading_curve import MENU, primes_through
from experiments.pascal_survivor_choice import MODULUS


def jump_size(root, remainder):
    """Use a power-of-two bound and two divisions to estimate the root increment."""
    power_bound = 1 << ((remainder.bit_length()+1)//2)
    upper = min(power_bound, remainder//(2*root+1))
    return remainder//(2*root+upper)


def jump_cutoff(a, delta, root):
    """Reuse the last failed test at a, with delta = a² − N and root = floor(√delta)."""
    remainder = delta - root*root + 2*a
    jump = jump_size(root, remainder)
    assert jump*(2*root+jump) <= remainder
    return a + 1 + root + jump


def missed_prefixes(n, s, limit):
    """Yield the last failed midpoint and its data for each prefix up to the first hit."""
    for j in range(1, limit+1):
        a = s+j
        delta = a*a-n
        root = isqrt(delta)
        if root*root == delta:
            break
        yield j, a, delta, root


def compare(s, j, a, delta, root):
    """All four cutoffs exclude candidates through the displayed endpoint, inclusive."""
    free = a+root
    jumped = jump_cutoff(a, delta, root)
    # Each reference method below spends one further square root.
    earlier = a+1+isqrt(j*(2*s+j+2))
    exact = a+1+isqrt(delta+2*a)
    assert free < jumped <= exact
    assert free < earlier <= exact
    return free, earlier, jumped, exact


@dataclass
class Census:
    cases: int = 0
    starting: int = 0
    free: int = 0
    earlier: int = 0
    jumped: int = 0
    exact: int = 0
    same_endpoint: int = 0
    same_candidates: int = 0
    better: int = 0
    worse: int = 0
    singletons: int = 0

    def observe(self, candidates, cuts):
        free, earlier, jumped, exact = cuts
        previous = sum(z > earlier for z in candidates)
        remaining = sum(z > jumped for z in candidates)
        reference = sum(z > exact for z in candidates)
        self.cases += 1
        self.starting += len(candidates)
        self.free += sum(z > free for z in candidates)
        self.earlier += previous
        self.jumped += remaining
        self.exact += reference
        self.same_endpoint += jumped == exact
        self.same_candidates += remaining == reference
        self.better += remaining < previous
        self.worse += remaining > previous
        self.singletons += remaining == 1


def bounded():
    """Use precisely the common-width pairs from pascal_width_cap.census."""
    primes = primes_through(251)
    products = 0
    rows = {}
    total = Census()
    for p in primes:
        if p <= 31:
            continue
        width = p.bit_length()
        for q in primes:
            n = p*q
            if not p < q < 2**width or n.bit_length() != 2*width:
                continue
            products += 1
            s = isqrt(n)
            candidates = [z for z in range(s+1, 2**width) if gcd(z, 2*MODULUS) == 1]
            assert q in candidates
            misses = 0
            for j, a, delta, root in missed_prefixes(n, s, 2**width):
                misses += 1
                cuts = compare(s, j, a, delta, root)
                free, earlier, jumped, exact = cuts
                assert exact < q
                for z in candidates:
                    assert (z > free) == (z*z+n > 2*a*z)
                    assert (z > exact) == (z*z+n >= 2*(a+1)*z)
                rows.setdefault(j, Census()).observe(candidates, cuts)
                total.observe(candidates, cuts)
                if n == 48443:
                    assert (s, a, delta, root, len(candidates)) == (220, 221, 398, 19, 14)
                    assert cuts == (240, 243, 250, 250)
                    assert [z for z in candidates if z > earlier] == [245, 249, 251]
                    assert [z for z in candidates if z > jumped] == [251]
            assert misses + 1 == (p+q)//2-s

    assert products == 204
    assert total == Census(240, 5308, 3024, 2476, 2309, 2248, 168, 200, 145, 19, 22)
    assert rows[1] == Census(91, 1820, 1411, 1131, 1087, 1027, 23, 52, 50, 19, 5)
    assert rows[2] == Census(58, 1272, 758, 635, 585, 584, 54, 57, 35, 0, 4)
    assert all(row.same_endpoint == row.cases for j, row in rows.items() if j >= 3)
    print(f"{products} products, counting each failed prefix separately")
    for j, row in sorted(rows.items()):
        print(f"Failed prefix length {j}: {row}, discarded by jump={row.starting-row.jumped}")
    print("All prefixes:", total)


def eligible_count(n, lo, hi):
    """Check all five histogram totals against direct divisibility inclusion-exclusion."""
    expected = sum(sign*(hi//d-lo//d) for sign, d in signed_products((2, *MENU)))
    assert all(sum(counts) == expected for counts in histograms_between(n, lo, hi).values())
    return expected


def full_width():
    """Use only the public product and the common 1,024-bit width of the synthetic pair."""
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    cases = json.loads(path.read_text())
    n = int(next(case["n"] for case in cases if case["id"] == "sparse-product-positions-2048"))
    assert n.bit_length() == 2048
    s, hi = isqrt(n), 2**1024-1
    starting = eligible_count(n, s, hi)
    assert starting.bit_length() == 1021
    expected = {1: (511, 511, 512, 512, 509, 507), 256: (515, 515, 515, 515, 505, 486)}
    checked = set()
    for j, a, delta, root in missed_prefixes(n, s, 256):
        if j not in expected:
            continue
        cuts = compare(s, j, a, delta, root)
        remaining = [eligible_count(n, cut, hi) for cut in cuts]
        assert all(count.bit_length() == 1021 for count in remaining)
        free, earlier, jumped, exact = remaining
        assert free > earlier > jumped > exact
        removed = [starting-count for count in remaining]
        bits = tuple(count.bit_length() for count in removed + [earlier-jumped, jumped-exact])
        assert bits == expected[j]
        checked.add(j)
        print(f"2,048-bit control, prefix length {j}, bit lengths of discarded counts "
              f"(free, earlier, jump, exact) = {bits[:4]}, "
              f"jump fraction discarded={(starting-jumped)/starting:.12e}, "
              f"bit lengths of count differences (earlier vs jump, jump vs exact) = {bits[4:]}, "
              f"remaining count has {jumped.bit_length()} bits")
    assert checked == set(expected)


if __name__ == "__main__":
    bounded()
    full_width()
