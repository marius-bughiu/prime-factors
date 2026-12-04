"""Direct binomial controls for a shared product prefix, product suffix and residue prefix."""
from math import comb, isqrt


def primes_in(lower, upper):
    return [p for p in range(lower + 1, upper + 1)
            if all(p % divisor for divisor in range(2, isqrt(p) + 1))]


def census():
    # Compare three leading bits, padded to the common 20-bit product width.
    histogram = [0] * 8
    first = {}
    tested = 0
    for p in primes_in(768, 896):
        for q in primes_in(904, 1023):
            n = p * q
            if (n >> 17, n % 16) != (6, 5):
                continue
            c = comb(n - 1, 2 * isqrt(n)) % n
            tested += 1
            if c >> 17 == 3:
                word = c % 8
                histogram[word] += 1
                first.setdefault(word, (n, p, q, c))
    return tested, histogram, first


if __name__ == "__main__":
    tested, histogram, first = census()
    assert histogram == [3, 3, 2, 5, 3, 2, 2, 3]
    assert first[0] == (803701, 811, 991, (991 - 1) * (991 - 2) // 2 - 811)
    print(f"{tested} direct binomial evaluations; {sum(histogram)} share both prefixes and the product suffix")
    for word, count in enumerate(histogram):
        n, p, q, c = first[word]
        print(f"{word:03b}: {count} products; example {n} = {p} * {q}, C = {c}")
