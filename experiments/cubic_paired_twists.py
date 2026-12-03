"""Bounded census of opposite evaluations of the compressed cubic polynomial."""

import argparse
from bisect import bisect
from collections import Counter
from math import comb, isqrt


def primes(limit):
    marked = bytearray([1])*(limit+1)
    marked[:2] = bytes(2)
    for i in range(2, isqrt(limit)+1):
        if marked[i]:
            marked[i*i::i] = bytes((limit-i*i)//i+1)
    return [i for i in range(2, limit+1) if marked[i]]


def opposite_values(p):
    """Compute P(1), P(-1) over the integers using consecutive coefficient ratios."""
    a = (p-5)//6
    value = comb(p+1, 2)*comb(3*a+2, a)
    even, odd = value, 0
    for k in range(a):
        top = value*(p+2+3*k)*(p+3+3*k)*(a-k)
        bottom = (k+1)*(3*k+4)*(3*k+5)
        value, remainder = divmod(top, bottom)
        if remainder:
            raise ArithmeticError("nonintegral compressed coefficient")
        if (k+1) % 2:
            odd += value
        else:
            even += value
    return even+odd, even-odd


def census(limit):
    small = primes(2*limit)
    counts, exceptions = Counter(), []
    for p in small[:bisect(small, limit)]:
        if p % 6 != 5:
            continue
        plus, minus = opposite_values(p)
        for q in small[bisect(small, p//2):bisect(small, 2*p-1)]:
            if q % 6 != 1:
                continue
            flags = (plus % q == 0, minus % q == 0)
            counts[flags] += 1
            if all(flags):
                exceptions.append((p, q))
    return counts, exceptions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2351)
    args = parser.parse_args()
    if not 5 <= args.limit <= 9000:
        parser.error("choose an inert-prime limit between 5 and 9000")
    totals, failures = census(args.limit)
    for flags in ((False, False), (True, False), (False, True), (True, True)):
        print(f"zero at opposite reciprocal sites {flags}: {totals[flags]}")
    print(f"both zero: {failures}")
