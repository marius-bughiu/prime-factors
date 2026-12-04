"""Measure how far a first-power Pascal menu runs on a complete small cohort."""
from math import isqrt, prod

from experiments.pascal_odd_prime_roots import discriminant, prime, raw, roots_at


def observe(n, width, primes):
    """Stop when individually unique, unramified readings identify an integer of width bits."""
    ceiling = 1 << width
    c = raw(n)
    modulus, value = 1, 0
    retained = []
    queries = 0
    for ell in primes:
        queries += 1
        reading = c % ell
        disc = discriminant(n % ell, reading) % ell
        if pow(disc, (ell - 1) // 2, ell) != ell - 1:
            continue
        residues = roots_at(n % ell, reading, ell)
        assert len(residues) == 1
        value += modulus * ((residues[0] - value) * pow(modulus, -1, ell) % ell)
        modulus *= ell
        retained.append(ell)
        if modulus >= ceiling:
            return value, queries, retained
    raise AssertionError("bounded enumeration exhausted")


def check():
    primes = [ell for ell in range(3, 1482, 2) if prime(ell)]
    assert len(primes) == 233 and prod(primes[:-1]) < 2**2048 <= prod(primes)
    pairs = [(p, q) for p in primes if p <= 63 for q in primes if p < q < 2*p]
    records = []
    nchecks = 0
    for p, q in pairs:
        n = p*q
        c = raw(n)
        d = ((q - 3) // 2)**2 - 2*p
        # Independently compare both square indicators, including zeros of the resultant.
        for ell in primes[:25]:
            squares = {i*i % ell for i in range(ell)}
            assert (d % ell in squares) == (discriminant(n, c) % ell in squares)
            nchecks += 1
        value, queries, kept = observe(n, q.bit_length(), primes)
        assert value == q and n % value == 0
        records.append((queries, n, kept))
    assert len(records) == 108
    worst, _, _ = max(records)
    print(f"{len(records)} balanced products, {nchecks} local square-class comparisons")
    print(f"maximum {worst} readings, through prime {primes[worst-1]}")
    for queries, n, kept in records:
        if queries == worst:
            print(f"N={n}, retained {kept}")
    p, q = 3461, 4231
    n = p*q
    value, queries, kept = observe(n, q.bit_length(), primes)
    assert value == q
    print(f"N={n}, {queries} readings, retained {kept}")
    value, queries, kept = observe(25199, 8, primes)
    assert (value, queries, kept) == (223, 14, [13, 19, 47])
    print(f"N=25199, {queries} readings, retained {kept}")
    print("233 odd primes through 1481 recover the full 2048-bit reading directly")


if __name__ == "__main__":
    check()
