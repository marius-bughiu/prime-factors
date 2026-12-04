"""Check the bit-by-bit information in an already reduced Pascal entry."""
from collections import Counter
from itertools import product
from math import comb, isqrt

from experiments.truncated_product import prime


def equation(n, c, u):
    return 4*u**3 - (2*c+1)*u - n - c


def recover_suffix(n, c, width):
    """Return half the odd factor modulo 2^width, from the supplied c suffix."""
    bits = 0
    u = 0
    steps = 0
    while bits < width:
        bits = min(2*bits+2, width)
        modulus = 1 << bits
        slope = 12*u*u - (2*c+1)
        u = (u - equation(n, c, u)*pow(slope, -1, modulus)) % modulus
        assert equation(n, c, u) % modulus == 0
        steps += 1
    return u, steps


def main():
    # Exhaustively check the inverse relation in both directions. These n
    # include even and composite integers outside the semiprime identity.
    for n, width in product(range(13), range(7)):
        modulus = 1 << width
        roots = [recover_suffix(n, c, width)[0] for c in range(modulus)]
        assert sorted(roots) == list(range(modulus))
        for c, u in enumerate(roots):
            assert [v for v in range(modulus) if equation(n, c, v) % modulus == 0] == [u]

    totals = Counter()
    for p in range(3, 128, 2):
        if not prime(p):
            continue
        for q in range(p+2, 2*p, 2):
            if not prime(q):
                continue
            n = p*q
            coefficient = comb(n-1, 2*isqrt(n))
            reduced = coefficient % n
            assert equation(n, reduced, q//2) == 0
            width = q.bit_length()-2
            modulus = 1 << width
            low = reduced % modulus
            u, steps = recover_suffix(n, low, width)
            assert modulus*2 + 2*u + 1 == q
            # This variant deliberately skips reduction by n. It checks
            # whether the difference in observations matters in the census.
            wrong_u, _ = recover_suffix(n, coefficient % modulus, width)
            totals['unreduced_misses'] += wrong_u != u
            totals['pairs'] += 1
            if (p, q) == (71, 127):
                assert (reduced, low, u, steps) == (7804, 28, 31, 2)
                print('9017: canonical residue 7804; five low bits 28; '
                      'half-factor suffix 31; restored factor 127 in two updates.')
    assert totals['pairs'] == 330
    print(dict(totals))
    # A full-width test of the permutation for known input u. No binomial
    # observation or factor discovery is attributed to this synthetic check.
    width = 1022
    modulus = 1 << width
    n = (1 << 2047) + 41
    target = (1 << 1019) + (1 << 820) + 43
    c = ((4*target**3-target-n)*pow(2*target+1, -1, modulus)) % modulus
    recovered, steps = recover_suffix(n, c, width)
    assert recovered == target and steps == 9
    print('Synthetic 1022-bit permutation control: nine updates.')


if __name__ == '__main__':
    main()
