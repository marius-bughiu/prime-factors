"""Predict the worst 7-unit projected error from a signed square class.

Run python3 -m experiments.sieve_worst_error. The prime factors supplied here
belong to the public companion modulus T. The integer N is used as a product.
"""

from math import gcd, isqrt, prod


N = 903_042_877_286_993


def signed_representatives(n, primes):
    """First magnitude and all its signs with Ne a unit square modulo T."""
    for size in range(1, prod(primes)):
        hits = [e for e in (-size, size)
                if all(pow(n*e % p, (p-1)//2, p) == 1 for p in primes)]
        if hits:
            return size, hits
    raise ValueError("The fixed input has no unit square-class representative")


def predict(n, primes):
    companion = prod(primes)
    modulus = 7*companion
    cap = isqrt(modulus)
    size, hits = signed_representatives(n, primes)
    if not (14 <= cap < modulus and 2*size*cap < companion and 6*size < cap-6):
        return size, []
    rows = []
    for e in hits:
        for square in (1, 2, 4):
            # Solve N(e+Th)=square modulo 7; h=0 allows denominator one.
            h = (square*pow(n, -1, 7)-e)*pow(companion, -1, 7) % 7
            if h == 0:
                continue
            sign = 1 if e > 0 else -1
            residue = -sign*pow(h, -1, 7) % 7
            last = cap-(cap-residue) % 7
            slope = (e+companion*h) % modulus
            error = companion-abs(e)*last
            rows.append((error, slope, last))
    assert rows and len(rows) <= 6
    return size, rows


def exhaustive(n, companion):
    """Independent enumeration used only to validate the predictions."""
    modulus = 7*companion
    cap = isqrt(modulus)
    inverse = pow(n, -1, modulus)
    slopes = {j*j*inverse % modulus for j in range(1, modulus) if gcd(j, modulus) == 1}
    denominators = [a for a in range(1, cap+1) if a % 7]
    return {s: min(abs((a*s+modulus//2) % modulus-modulus//2) for a in denominators)
            for s in slopes}


def main():
    for primes in ((13, 17), (241,), (1033,), (3, 5, 11, 13), (10007,)):
        companion = prod(primes)
        size, rows = predict(N, primes)
        values = exhaustive(N, companion)
        worst = max(values.values())
        if rows:
            assert max(err for err, _, _ in rows) == worst
            assert {s for err, s, _ in rows if err == worst} == {s for s in values if values[s] == worst}
            assert all(values[s] == err for err, s, _ in rows)
            print(f"T={companion}: E={size}; {len(rows)} predicted rows out of {len(values)}, "
                  f"exact maximum {worst}.")
        else:
            assert companion in (241, 2145)
            print(f"T={companion}: E={size}; finite hypotheses fail, exhaustive maximum {worst}.")
        if companion == 10007:
            assert (size, worst) == (1, 9749)
            # A larger signed representative also gives a sizable local error.
            j, m = 4805, 7*companion
            s = j*j*pow(N, -1, m) % m
            assert (s, values[s]) == (60047, 8707)


if __name__ == "__main__":
    main()
