"""Rigorous fixed-word square-sieve error bounds on the 3·5·7 wheel.

Run with python3 -m experiments.signed_band_wheel_limit. No factorization
data is supplied. Every numerical inequality uses outward integer or rational
rounding. The two directions are residues of the first and second digit sums.
"""

from fractions import Fraction
from itertools import product
from math import factorial, gcd, isqrt, prod

from experiments.signed_band_residue_mixing import counts, synthetic_word
from experiments.signed_band_residue_sieve import _baseline, _filtered


# An integer bound x represents x / SCALE.
SCALE = 10**12
PRIMES = (3, 5, 7)


def ceil_div(a, b):
    return -(-a // b)


def arctan_interval(d):
    """Alternating series at 1/d, truncated after 16 and 17 terms."""
    start = sum(Fraction((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(16))
    return start, start + Fraction(1, 33*d**33)


def pi_interval():
    # Machin's identity follows from tan(4 atan(1/5) - atan(1/239))=1.
    a, b = arctan_interval(5)
    c, d = arctan_interval(239)
    lo, hi = Fraction(3141592653589793, 10**15), Fraction(3141592653589794, 10**15)
    assert lo < 16*a-4*d <= 16*b-4*c < hi
    return lo, hi


def cosine_ceils(m):
    """Upper bound SCALE*cos(2*pi*j/m) for every j."""
    lo, hi = pi_interval()
    out = []
    for j in range(m):
        u = Fraction(2*min(j, m-j), m)
        x = u*lo
        # The degree-28 Taylor remainder is at most x**29 / 29!
        # and |cos(u*pi)-cos(x)| <= |u*pi-x|.
        a = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(15))
        upper = (a+x**29/factorial(29)+u*(hi-lo))*SCALE
        out.append(min(SCALE, ceil_div(upper.numerator, upper.denominator)))
    return out


def local_coefficients(p):
    """Upper bounds for absolute normalized square-mask Fourier coefficients."""
    cosines = cosine_ceils(p)
    squares = {i*i % p for i in range(p)}
    cells = [(s, t) for s in range(p) for t in range(p)
             if ((1-s-t)**2-4*s*t) % p in squares]
    differences = [[0]*p for _ in range(p)]
    for s, t in cells:
        for x, y in cells:
            differences[(x-s) % p][(y-t) % p] += 1
    table = []
    for u in range(p):
        row = []
        for v in range(p):
            # The squared absolute coefficient is the cosine sum over all
            # ordered pairs of cells, divided by p^4.
            raw = sum(differences[x][y]*cosines[(u*x+v*y) % p]
                      for x in range(p) for y in range(p))
            square = ceil_div(raw*SCALE, p**4)
            assert square >= 0
            root = isqrt(square)
            row.append(root + (root*root != square))
        table.append(row)
    return table, Fraction(len(cells), p**2)


def mul_upper(a, b):
    return ceil_div(a*b, SCALE)


def pow_upper(base, n):
    result = SCALE
    while n:
        if n % 2:
            result = mul_upper(result, base)
        base = mul_upper(base, base)
        n //= 2
    return result


def wheel_tables(primes):
    """Factor the square mask by CRT, preserving its character phase.

    The global cell (s,t) is the independent product of the local square
    cells. A character k modulo m at local coordinates modulo p has index
    k*(m/p)^(-1) mod p. Thus the normalized sum over all cells factors as
    a product of the local normalized sums; their absolute values multiply.
    The actual colored word is shared across primes throughout the test.
    """
    m = prod(primes)
    assert len(set(primes)) == len(primes)
    cosines = cosine_ceils(m)
    tables = []
    density = Fraction(1)
    for p in primes:
        coef, rate = local_coefficients(p)
        tables.append((p, pow(m//p, -1, p), coef))
        density *= rate
    mask, step_sq = [], []
    for i, j in product(range(m), repeat=2):
        value = SCALE
        for p, inv, local in tables:
            value = mul_upper(value, local[(inv*i) % p][(inv*j) % p])
        mask.append(value)
        # |1 + exp(2pi*i/m) + exp(2pi*j/m)|^2 / 9
        step_sq.append(min(SCALE, max(0, ceil_div(
            3*SCALE+2*(cosines[i]+cosines[j]+cosines[(i-j) % m]), 9))))
    return m, density, mask, step_sq


def error_upper(tables, h):
    """Bound |passing fraction - grid density| uniformly over every word.

    Fourier inversion expresses the difference as a sum over nonzero k.
    Its mask coefficient has magnitude mask(n*k) because the square grid
    at invertible n is n times the square grid at 1. Its digit terms have
    magnitudes |F(d*k)|, F(i,j)=(1+e(i/m)+e(j/m))/3. AM-GM bounds their
    product by the average of their h-th powers. For each d the change
    k -> d*k gives a sum with mask(t*k), t=n/d a unit. The largest of
    these finitely many sums bounds the average. CRT factors only the mask.

    Each term decreases with h. An even h here also bounds every larger
    word length, including odd lengths, by the same argument.
    """
    assert h > 0 and h % 2 == 0
    m, _, mask, step_sq = tables
    rates = [pow_upper(x, h//2) for x in step_sq]
    # Precompute modular multiplications so the loop sums each frequency
    # once for each unit. Only the frequency (0,0) is excluded.
    worst = 0
    for t in range(1, m):
        if gcd(t, m) != 1:
            continue
        residues = [(i*t) % m for i in range(m)]
        total = sum(mask[m*residues[i]+residues[j]]*rates[m*i+j]
                    for i in range(m) for j in range(m) if i or j)
        worst = max(worst, total)
    return Fraction(worst, SCALE**2)


def main():
    # This nine-digit word is small enough to check every true square.
    # The long-word bounds below apply independently of this example.
    n = 547531
    nonempty, roots, hits = _baseline(n)
    assert (nonempty, roots, sum(hits.values())) == (18660, 14142, 2)
    for primes, expected_roots, expected_buckets in (
            ((3,), 8990, 81), ((3, 5), 5540, 3888), ((3, 5, 7), 3068, 18954)):
        costs, survivors = _filtered(n, primes)
        assert survivors == hits
        assert (costs["integer_roots"], costs["bucket_tests"]) == (expected_roots, expected_buckets)
        print(f"{n}, modulus {prod(primes)}: {expected_roots} integer roots, "
              f"{expected_buckets} modular bucket tests, both square hits retained")
    tables = wheel_tables(PRIMES)
    m, density, _, _ = tables
    assert density == Fraction(8, 35)
    for h, numerator in ((256, 276), (512, 250), (672, 245), (1024, 239)):
        error = error_upper(tables, h)
        assert density+error < Fraction(numerator, 1000)
        # A higher exact fixed-word lower bound follows by subtracting error.
        lo = (density-error)*10**7
        hi = (density+error)*10**7
        print(f"m={m} h>={h} pass interval "
              f"[{lo.numerator//lo.denominator}/10^7, "
              f"{ceil_div(hi.numerator, hi.denominator)}/10^7]")
    # Compare against a full 105-by-105 histogram for one independent actual
    # 2,048-bit canonical input. Its arithmetic expression is fixed upstream.
    n, word = synthetic_word(512)
    passed, total = counts(n, word, m)
    assert gcd(n, m) == 1
    assert abs(Fraction(passed, total)-density) <= error_upper(tables, len(word))
    bucket = (passed*10**10)//total
    print(f"2,048-bit control h=512: pass fraction in [{bucket}, {bucket+1}]/10^10")
    # Direct coloring histograms are independent of the transform tables.
    # Check repeated unit digits and a word with signs and varied positions
    # on a smaller wheel where avoiding all residues would be impossible.
    small = wheel_tables((3, 5))
    err = error_upper(small, 64)
    for n, word in ((64, [1]*64), (128, [2]*64),
                    (7, [(-1)**i * 2**(i % 9) for i in range(64)])):
        assert gcd(n, small[0]) == 1
        passed, total = counts(n, word, small[0])
        assert abs(Fraction(passed, total)-small[1]) <= err


if __name__ == "__main__":
    main()
