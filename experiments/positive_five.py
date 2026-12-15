"""Measure the positive norm-five sum restriction on deliberately selected inputs.

All products have two equal-width prime factors and fill twice the factor width.
The ordinary and restricted runs each construct their own wheel. The independent
checks and the expected factors are used only after the actual searches.
"""
from math import gcd, isqrt

INPUTS = (2_503_851_481, 162_600_751, 136_995_319)
MODULI = (5, 25, 125, 625)


def residues(n, m, restricted):
    """Return possible sums mod m and counts of regular and singular construction steps."""
    assert m in MODULI and n % 5 in (1, 4)
    a = 1 if n % 5 == 1 else 2
    # Regular pairs give every multiple of five. Singular pairs have
    # both coordinates equal to the same signed a modulo five.
    regular = m//5 if not restricted or a == 2 else 0
    values = {5*j for j in range(regular)}
    if restricted and a == 2:
        return values, regular, 0
    if m == 5:
        values.update((2*a, m-2*a))
        return values, regular, 1
    # Write x = ±(a+5u), y = ±(a+5v) with matching signs.
    # Only u and v modulo h affect the sum. Here h divides 25.
    h, c = m//25, (n-a*a)//5
    inv = 1 if a == 1 else (m+1)//2
    for u in range(h):
        v = (c-a*u)*inv*(1-5*u*inv) % h
        t = inv*(n+a*a-25*u*v) % m
        values.update((t, m-t))
    return values, regular, h


def search(n, m, restricted):
    """Price the full interval by complete periods, then stop at the first square."""
    assert n.bit_length() % 2 == 0 and gcd(n, 60) == 1
    limit = (1 << (n.bit_length()//2))-1
    lo = isqrt(4*n)+1
    hi = limit + n//limit
    if restricted and lo*lo-4*n != 5:
        raise ValueError("the first upper norm did not supply a square root of five")
    # Every unit modulo twelve is its own inverse, including m.
    base = {(x+n*x) % 12 for x in (1, 5, 7, 11)}
    values, regular, singular = residues(n, m, restricted)
    period = 12*m
    blocks, tail = divmod(hi-lo+1, period)
    mask = count = 0
    for r in values:
        for b in base:
            t = r + m*((b-r)*m % 12)
            shift = (t-lo) % period
            mask |= 1 << shift
            count += blocks + (shift < tail)
    # One regular insertion or one pair of signed insertions per setup step.
    # Each CRT combination costs one phase calculation and one mask insertion.
    setup = (regular, singular, len(values), len(base)*len(values))
    tests = 0
    for start in range(lo, hi+1, period):
        todo = mask
        while todo:
            bit = todo & -todo
            s = start + bit.bit_length()-1
            if s > hi:
                break
            todo ^= bit
            delta = s*s-4*n
            root = isqrt(delta)
            tests += 1
            if root*root == delta:
                return ((s-root)//2, (s+root)//2), setup, count, tests
    return None, setup, count, tests


def check_menus():
    """Compare every eligible product residue with the direct local factor pairs."""
    for m in MODULI:
        for n in range(1, m):
            if n % 5 not in (1, 4):
                continue
            for restricted in (False, True):
                direct = {(x+n*pow(x, -1, m)) % m for x in range(m)
                          if x % 5 and (not restricted or x % 5 in (1, 4))}
                assert direct == residues(n, m, restricted)[0]


def replay():
    expected = {
        2_503_851_481: (38_239, 65_479),
        162_600_751: (10_181, 15_971),
        136_995_319: (8_431, 16_249),
    }
    print("N m restricted (regular, singular pairs, distinct, CRT) interval tests")
    for n in INPUTS:
        for m in MODULI:
            for restricted in (False, True):
                pair, setup, count, tests = search(n, m, restricted)
                assert pair == expected[n] and pair[0]*pair[1] == n
                # Independent full period and interval enumeration, outside the counts.
                period = 12*m
                direct = {(x+n*pow(x, -1, period)) % period for x in range(period)
                          if gcd(x, period) == 1 and (not restricted or x % 5 in (1, 4))}
                assert len(direct) == setup[3]
                assert {s % m for s in direct} == residues(n, m, restricted)[0]
                limit = (1 << (n.bit_length()//2))-1
                eligible = [s for s in range(isqrt(4*n)+1, limit+n//limit+1)
                            if s % period in direct]
                assert (count, tests) == (len(eligible), eligible.index(sum(pair))+1)
                print(n, m, restricted, setup, count, tests)


if __name__ == "__main__":
    replay()
    check_menus()
