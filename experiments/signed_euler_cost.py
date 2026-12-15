"""Finite DFT controls for matched direct and reflected Euler quotients."""
import cmath
from math import gcd, log, pi, sin


def chi(k):
    return (0, 1, 0, -1)[k % 4]


def probe(N):
    assert N % 4 == 3
    level = 4 * N
    # Complete table, including an explicit gcd at zero. This is diagnostic work.
    eta = [chi(k) * (gcd(k, N) == 1) for k in range(level)]
    first = next(k for k in range(1, N) if eta[k] != chi(k))
    # Negative-exponent transform, normalized by χ(N) times the base transform.
    modes = sorted({1, 2, 3, 5, 7, first, N // first, N})
    normalized = {
        h: sum(eta[k] * cmath.exp(-2j*pi*((k*h) % level)/level)
               for k in range(level)) / (2j)
        for h in modes
    }
    # Assign the two local signs to validate the predictions after the DFT.
    p, q = (first, N // first) if chi(first) == 1 else (N // first, first)
    assert p*q == N and chi(p) == 1 and chi(q) == -1
    def expected(h):
        return chi(h) * (1 - p * (h % p == 0)) * (1 - q * (h % q == 0))
    assert all(abs(normalized[h] - expected(h)) < 1e-8 for h in modes)
    print(f'N={N}, first mismatch={first}, gcds={level}, '
          f'DFT terms={level * len(modes)}, modes={[(h,expected(h)) for h in modes]}')
    for t in (1, 16):
        c, u = t*log(N)/2, t*(log(q)-log(p))/2
        approx = (sin(c)/2, sin(2*c)/2)
        true = (sin(u), sin(2*u))
        err = max(abs(a-b) for a,b in zip(approx,true))
        bound = abs(sin(c))**3/10
        assert err + 1e-12 >= bound
        print(f't={t}, matched pair={approx}, actual pair={true}, '
              f'max error={err:.9f}, lower bound={bound:.9f}')


if __name__ == '__main__':
    for product in (35, 8611, 39407):
        probe(product)
