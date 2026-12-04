"""Enumerate odd-prime root classes for actual central Pascal residues on small products."""
from collections import Counter
from functools import lru_cache
from math import comb, isqrt

MENU = (3, 5, 7, 11, 13)


def raw(n):
    return comb(n - 1, 2 * isqrt(n)) % n


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@lru_cache(maxsize=None)
def square_residues(m):
    return {i * i % m for i in range(m)}


def cubic(x, n, c):
    return x**3 - 3*x*x + (2 - 2*c)*x - 2*n


def discriminant(n, c):
    u, v = -1 - 2*c, -2*(c + n)
    return -4*u**3 - 27*v*v


def triple(n, c, prime_modulus):
    return (1 + 2*c) % prime_modulus == 0 and (
        (2*(n+c)) % prime_modulus == 0 or prime_modulus == 3)


def roots_at(n, c, modulus):
    return [x for x in range(modulus) if cubic(x, n, c) % modulus == 0]


def check():
    transitions = Counter()
    pairs = 0
    primes = [p for p in range(3, 127, 2) if prime(p)]
    for p in primes:
        if p > 63:
            break
        for q in primes:
            if not p < q < 2*p:
                continue
            n = p*q
            c = raw(n)
            disc = discriminant(n, c)
            assert disc == ((q-3)**2 - 8*p)*(2*q*q - 3*q + 2*p)**2
            assert ((q-3)**2 - 8*p) % 16 in (8, 12)
            if p > 3:
                assert (c+p) % 3 == 0
            pairs += 1
            for ell in MENU:
                if n % ell == 0:
                    continue
                is_triple = triple(n, c, ell)
                counts = []
                for exponent in (1, 2, 3):
                    m = ell**exponent
                    roots = roots_at(n, c, m)
                    assert q % m in roots
                    nonsquare = disc % m not in square_residues(m)
                    predicted = (nonsquare or is_triple) if exponent == 1 else (nonsquare and not is_triple)
                    assert (len(roots) == 1) == predicted
                    counts.append(len(roots))
                transitions[counts[0], counts[1]] += 1
    print(f"{pairs} products, {sum(transitions.values())} eligible product-prime pairs")
    print(f"unique at both precisions: {transitions[1, 1]}")
    print(f"two roots becoming unique: {transitions[2, 1]}")
    print(f"unique at the prime and ambiguous at its square: "
          f"{sum(count for (a, b), count in transitions.items() if a == 1 and b > 1)}")

    n, ell = 91, 11
    c = raw(n)
    assert roots_at(n, c, ell) == [2, 6]
    assert roots_at(n, c, ell**2) == [13]
    print(f"N={n}, C={c}: roots 2 and 6 modulo 11, only 13 modulo 121")

    n = 19_897
    c = raw(n)
    assert c == 19_009 and roots_at(n, c, 11) == [2, 10]
    assert roots_at(n, c, 121) == [197 % 121]
    print(f"N={n}, C={c}: roots 2 and 10 modulo 11, only 76 modulo 121")

    n, ell = 35, 3
    c = raw(n)
    disc = discriminant(n, c)
    assert all(disc % (ell**j) in square_residues(ell**j) for j in (1, 2, 3))
    assert disc % 81 not in square_residues(81)
    for k in range(1, 5):
        high = roots_at(n, c, ell**(k+3))
        assert len(high) > 1 and {x % ell**k for x in high} == {7 % ell**k}
    print("N=35, C=10: three extra trits suffice for every requested digit count; checked k=1..4")

    p, q, m = 3461, 4231, 5*7*11
    assert prime(p) and prime(q) and p % m == q % m == m-4
    n, c = p*q, raw(p*q)
    assert (n % m, c % m) == (16, 19)
    full = roots_at(n, c, m)
    assert all(len(roots_at(n, c, ell)) == 3 for ell in (5, 7, 11))
    assert len(full) == 27 and q % m in full
    print(f"N={n}, C={c}: all 27 CRT candidates appear modulo 385")


if __name__ == "__main__":
    check()
