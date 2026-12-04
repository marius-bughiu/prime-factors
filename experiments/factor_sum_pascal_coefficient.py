"""Bounded integer checks of a coarse Pascal read at twice the square root.

Run with python3 -m experiments.factor_sum_pascal_coefficient. Binomials
are computed as full integers only on the small census; the experiment
charges their size separately from decoding an already supplied residue.
"""

from collections import Counter
from math import comb, gcd, isqrt

from experiments.truncated_product import prime


def census():
    totals = Counter()
    early = []
    for p in range(3, 128, 2):
        if not prime(p):
            continue
        for q in range(p+2, 2*p, 2):
            if not prime(q):
                continue
            n = p*q
            root = isqrt(n)
            k = 2*root
            integer = comb(n-1, k)
            coefficient = integer % n
            reading = 2*coefficient % n
            target = p+q-2
            assert gcd(comb(n-1, target)+target+1, n) == q
            assert 2*coefficient % p == (q-1)*(q-2) % p
            assert coefficient % q == (1-p) % q
            assert all(comb(n-1, r) % n == coefficient
                       for r in range(2*p, min(3*p, 2*q), 2))
            value = (q-1)*(q-2)-2*p
            assert value % n == reading
            assert 2*coefficient == value
            # The original residue is enough, with no choice of lift.
            # Check every error in both the basic and parity-corrected budgets.
            for error in range(min(coefficient, (3*q-10)//2)+1):
                z = coefficient-error
                low_root = isqrt(2*z)
                if 2*error < root:
                    assert low_root+3 == q
                assert 2*((low_root+1)//2)+3 == q
                totals["raw_roundings"] += 1
            bucket = 1 << (n.bit_length()//2)
            if bucket >= 128:
                z = (coefficient//bucket)*bucket
                low_root = isqrt(2*z)
                assert 2*((low_root+1)//2)+3 == q
                totals["half_width"] += 1
                totals["parity_needed"] += (low_root+3 != q)
            assert (q-3)**2+root-1 <= value < (q-2)**2
            # Every one-sided error in the allowed range, not just examples
            # whose low digits happen to round conveniently.
            for error in range(min(root, reading+1)):
                z = reading-error
                assert (n < z+4*root) == (value < n)
                assert isqrt(z if n < z+4*root else z+n)+3 == q
                totals["roundings"] += 1
            assert (value >= n) == (q-p >= 6)
            assert all(((coefficient+r+1) % q == 0) == (r == target)
                       for r in range(q, 2*q))
            totals["pairs"] += 1
            totals["wrap" if value >= n else "no_wrap"] += 1
            totals["maximum_coefficient_bits"] = max(
                totals["maximum_coefficient_bits"], integer.bit_length())
            # From the least even sum above 2 sqrt(n) up to the true sum.
            for s in range(2*root+2, p+q, 2):
                if gcd(coefficient+s-1, n) == p:
                    early.append((n, p, q, s))
                    break
    return totals, early


def main():
    totals, early = census()
    assert totals["pairs"] == 330
    assert (totals["no_wrap"], totals["wrap"]) == (21, 309)
    assert len(early) == 14 and early[0] == (2993, 41, 73, 110)
    # The carry valuation and the residue measure different information.
    source, public, target = 989, 62, 64
    left, right = (comb(source-1, r) for r in (public, target))
    assert left % source == right % source == 838
    assert ((left & -left).bit_length()-1, (right & -right).bit_length()-1) == (5, 0)
    assert (comb(32, 2*isqrt(33)) % 33) == 12
    # 33=3*11 is outside q<2p. Neither coarse candidate is its larger prime.
    assert (isqrt(20)+3, isqrt(20+33)+3) == (7, 10)
    print(f"{totals['pairs']} balanced prime pairs; {totals['roundings']} permitted roundings passed the single-root rule.")
    print(f"{totals['raw_roundings']} raw roundings passed; "
          f"{totals['half_width']} half-width buckets, {totals['parity_needed']} parity corrections.")
    print(f"{totals['no_wrap']} first lifts, {totals['wrap']} second lifts; "
          f"{totals['maximum_coefficient_bits']} bits in the largest exact coefficient.")
    print(f"{len(early)} early smaller-prime hits during an even sum sweep; first {early[0]}.")


if __name__ == "__main__":
    main()
