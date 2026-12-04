"""Finite census of masks of canonical signed digits on eligible small prime pairs."""

from collections import Counter
from itertools import combinations
from math import gcd

from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through


def complementary(mask, count):
    """Use the subset without the top digit from each complementary pair."""
    if mask & (1 << (count - 1)):
        return mask ^ ((1 << count) - 1)
    return mask


def compare(n):
    word = signed_digits(n)
    size = len(word)
    sums = [0]
    for exponent, sign in word[:-1]:
        term = sign << exponent
        sums += [old + term for old in sums]
    good = {mask for mask, value in enumerate(sums) if 1 < gcd(n, value) < n}
    if not good:
        return None

    best = min(good, key=lambda mask: (bin(mask).count("1"), mask))
    witness = tuple(e for i, (e, _) in enumerate(word) if best & (1 << i))
    top = word[-1][0]
    # At larger strides the occupied exponents have the same order and
    # every interval restricts to an ordinary interval or its complement.
    singleton = interval = False
    for stride in range(2, top + 2):
        groups = [0] * stride
        for i, (exponent, _) in enumerate(word):
            groups[exponent % stride] |= 1 << i
        singleton |= any(complementary(mask, size) in good for mask in groups)
        if singleton:
            interval = True
            break
        if not interval:
            prefixes = [0]
            for mask in groups:
                prefixes.append(prefixes[-1] | mask)
            interval = any(complementary(a ^ b, size) in good for a, b in combinations(prefixes, 2))
    return singleton, interval, witness, sums[best], gcd(n, sums[best])


def periodic_controls():
    """Compare every raw shift with the gcd-period prediction before carrying."""
    cases = tested_masks = universal = 0
    for p in range(3, 128, 2):
        word = signed_digits(p)
        for stride in range(2, 9):
            count = 0
            common = stride
            for exponent, _ in word:
                common = gcd(common, exponent)
            for mask in range(1 << stride):
                def chosen(position):
                    return (mask >> (position % stride)) & 1
                holds = all(sum(s << e for e, s in word if chosen(j + e)) % p == 0
                            for j in range(stride))
                periodic = all(chosen(j) == chosen(j + common) for j in range(stride))
                assert holds == periodic
                count += int(holds)
            assert count == 2**common
            cases += 1
            tested_masks += 1 << stride
            universal += count
    return cases, tested_masks, universal


def census():
    counts = {}
    example = None
    primes = primes_through(1023)
    for width in range(5, 11):
        row = Counter()
        cohort = [p for p in primes if p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            n = p * q
            if n.bit_length() != 2 * width:
                continue
            row["pairs"] += 1
            result = compare(n)
            if result is None:
                continue
            singleton, interval, positions, total, factor = result
            row["arbitrary"] += 1
            row["singleton"] += int(singleton)
            row["interval"] += int(interval)
            if example is None and not interval:
                example = n, p, q, positions, total, factor
        counts[width] = (row["pairs"], row["singleton"], row["interval"], row["arbitrary"])
    return counts, example


def adaptive_controls():
    """Choose one of two masks from the actual upper signed word."""
    counts = Counter()
    primes = primes_through(511)
    for width in range(3, 10):
        scale = 1 << width
        cohort = [p for p in primes if p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            n = p * q
            if n.bit_length() != 2 * width:
                continue
            word = signed_digits(n)
            upper = sum(s << (e - width) for e, s in word if e >= width)
            assert upper in (n // scale, n // scale + 1)
            counts["products"] += 1
            counts["different_from_nearest"] += int(upper != (n + scale // 2) // scale)
            hits = []
            for tag in (0, 1):
                def keep(e):
                    return (e + upper + tag) % 3 == 0
                direct = sum(s << e for e, s in word if keep(e))
                high = sum(s << (width + j) for j, s in signed_digits(upper) if keep(width + j))
                low = sum(s << e for e, s in word if e < width and keep(e))
                assert high + low == direct
                hits.append(1 < gcd(n, direct) < n)
            counts["first"] += int(hits[0])
            counts["either"] += int(any(hits))
    return counts


if __name__ == "__main__":
    raw = periodic_controls()
    assert raw == (441, 32004, 1528)
    print("Raw all-shift checks, masks tested, and universal masks:", raw)
    counts, witness = census()
    assert counts == {
        5: (6, 3, 3, 3),
        6: (14, 0, 1, 2),
        7: (42, 14, 17, 17),
        8: (148, 13, 25, 33),
        9: (543, 28, 78, 121),
        10: (1718, 24, 179, 339),
    }
    assert witness == (2773, 47, 59, (0, 2, 6), -59, 59)
    assert compare(39271) == (False, False, (0, 3, 9), 519, 173)
    adaptive = adaptive_controls()
    assert adaptive == dict(products=755, different_from_nearest=124, first=11, either=15)
    print("Signed upper-word mask choices:", dict(adaptive))
    for width, row in counts.items():
        print(f"width {width}: pairs, singleton, cyclic interval, arbitrary subset = {row}")
    print("First arbitrary-only control (N, p, q, selected positions, sum, gcd):", witness)
