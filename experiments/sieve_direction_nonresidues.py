"""Finite quadratic-character checks for degenerate slopes at the sieve prime 7.

Run with python3 -m experiments.sieve_direction_nonresidues. All choices use
the product. The example changes the modulus; it does not factor an input.
"""

from collections import Counter
from math import gcd, isqrt, prod

from experiments.gap_coverage import primes_through
from experiments.projected_collision_rows import bracketing_rows


N = 903_042_877_286_993
SIEVE_PRIME = 7
AUXILIARIES = tuple(p for p in primes_through(251) if p not in (2, SIEVE_PRIME))


def directions(bound):
    return [(d, e) for d in range(1, bound+1) for e in range(-bound, bound+1) if e]


def excluded(n, ell, d, e):
    """True only for a negative Legendre sign; zero receives no credit."""
    return pow(n*d*e % ell, (ell-1)//2, ell) == ell-1


def direction_masks(bound):
    pairs = directions(bound)
    signs = {}
    for ell in AUXILIARIES:
        positive = negative = 0
        for i, (d, e) in enumerate(pairs):
            chi = pow(d*e % ell, (ell-1)//2, ell)
            if chi == 1:
                positive |= 1 << i
            elif chi == ell-1:
                negative |= 1 << i
        signs[ell] = positive, negative
    return (1 << len(pairs))-1, signs


def greedy_cover(n, masks):
    """Maximize newly excluded pairs at each step, breaking ties by least prime."""
    remaining, signs = masks
    available = {}
    for ell, (positive, negative) in signs.items():
        chi = pow(n % ell, (ell-1)//2, ell)
        if chi:
            available[ell] = negative if chi == 1 else positive
    choices, sizes = [], [bin(remaining).count("1")]
    while remaining:
        ell = min(available, key=lambda p: (-bin(remaining & available[p]).count("1"), p))
        after = remaining & ~available[ell]
        if after == remaining:
            raise ValueError(f"No cover in the fixed prime list for {n}")
        choices.append(ell)
        sizes.append(bin(after).count("1"))
        remaining = after
    return choices, sizes


def near_size_prime(n):
    for ell in AUXILIARIES:
        m = SIEVE_PRIME*ell
        if m < 1547:
            continue
        bound = isqrt(m)//SIEVE_PRIME
        if all(excluded(n, ell, d, e) for d, e in directions(bound)):
            return ell
    return None


def optimal_rows(n, m):
    inverse_n = pow(n, -1, m)
    slopes = {j*j*inverse_n % m for j in range(1, m) if gcd(j, m) == 1}
    cap = isqrt(m)
    rows = {s: bracketing_rows(s, m, cap)[0] for s in slopes}
    assert all(1 <= a <= cap and 0 < abs(t) <= m//(cap+1) for a, t in rows.values())
    return rows


def scale_price(n, primes, d, e):
    """Least scale for a primitive direction with a squarefree companion coprime to 7N.

    At each prime dividing the scale the congruence vanishes. At the other
    primes it requires a nonzero square root of Ne/d. CRT combines the roots.
    """
    assert gcd(d, e) == 1
    return prod(p for p in primes if d*e % p == 0 or excluded(n, p, d, e))


def compare_moduli():
    assert near_size_prime(N) == 241
    for m, expected in ((371, (78, 10)), (1547, (144, 15)),
                        (1687, (360, 0)), (7735, (288, 29))):
        rows = optimal_rows(N, m)
        blocked = {s: row for s, row in rows.items() if row[0] % SIEVE_PRIME == 0}
        assert (len(rows), len(blocked)) == expected
        print(f"m={m:4}, K={isqrt(m):2}: {len(blocked)}/{len(rows)} optimal slopes have 7|a.")
        if m == 371:
            assert all(excluded(N, 53, 1, e) for e in (-1, 1))
            assert blocked[51] == (7, -14)
        if m == 7735:
            assert all(any(excluded(N, p, d, e) for p in (5, 13, 17))
                       for d, e in directions(4))
            assert all(blocked[j*j*pow(N, -1, m) % m] == (35, 35) for j in (1, 443))
    print("53 excludes ±1; slope 51 still chooses (7,-14).")
    print("241 excludes all 50 signed pairs through 5, the full implied width at m=1687.")


def check_scale_prices():
    primes = (5, 13, 17)
    companion = prod(primes)
    squares = {j*j % companion for j in range(1, companion) if gcd(j, companion) == 1}
    for d, e in directions(6):
        if gcd(d, e) != 1:
            continue
        price = scale_price(N, primes, d, e)
        for u in range(1, 13):
            attainable = any(u*(v*d-N*e) % companion == 0 for v in squares)
            assert attainable == (u % price == 0)
    assert scale_price(N, (13, 17), 1, 1) == 1
    assert scale_price(N, primes, 1, 1) == 5
    print("Adding 5 prices the primitive direction (1,1) at scale 5; lanes 1 and 443 choose (35,35).")


def finite_menus():
    masks = {bound: direction_masks(bound) for bound in (4, 8)}
    expected = {4: ([73], [32, 0]), 8: ([241, 97, 37], [128, 28, 4, 0])}
    for bound, data in masks.items():
        choices, sizes = greedy_cover(N, data)
        assert (choices, sizes) == expected[bound]
        companion = prod(choices)
        implied = isqrt(SIEVE_PRIME*companion)//SIEVE_PRIME
        print(f"C={bound}: primes {choices}, remaining {sizes}, T={companion} "
              f"({companion.bit_length()} bits), implied bound {implied}.")
    # Exhausting the smaller box does not certify the changed denominator cap.
    m = SIEVE_PRIME*prod(expected[8][0])
    lane = 707155
    slope = lane*lane*pow(N, -1, m) % m
    assert gcd(lane, m) == 1 and bracketing_rows(slope, m, isqrt(m))[0] == (49, -70)
    print(f"The C=8 cover still admits (49,-70) on lane {lane} at its own modulus.")

    primes = primes_through(160099)
    left = [p for p in primes if 100000 < p < 100200]
    right = [p for p in primes if 159900 < p]
    products = [p*q for p in left for q in right]
    assert len(products) == 255 and Counter(map(near_size_prime, products)) == {241: 132, None: 123}
    print("First complete single-prime cover with 1547 ≤ 7ℓ and ℓ ≤ 251: 241 for 132/255 products.")
    for bound, data in masks.items():
        sizes, bits = Counter(), []
        closed = 0
        for n in products:
            choices, _ = greedy_cover(n, data)
            companion = prod(choices)
            sizes[len(choices)] += 1
            bits.append(companion.bit_length())
            closed += isqrt(SIEVE_PRIME*companion)//SIEVE_PRIME <= bound
        assert (sizes, closed, min(bits), max(bits)) == {
            4: ({1: 239, 2: 16}, 198, 7, 12), 8: ({2: 40, 3: 203, 4: 12}, 0, 11, 23)
        }[bound]
        print(f"Cohort C={bound}: prime-count frequencies {dict(sorted(sizes.items()))}, "
              f"T uses {min(bits)}–{max(bits)} bits, box covers implied width for {closed}/255.")


if __name__ == "__main__":
    compare_moduli()
    check_scale_prices()
    finite_menus()
