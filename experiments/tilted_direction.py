"""Reproduce the forced-direction examples in PrimeFactors.TiltedDirection.

Run from the repository root with python3 -m experiments.tilted_direction.
The large case is a construction from chosen factors. Only the small case
runs the product-only search.
"""

from argparse import ArgumentParser
from math import gcd, isqrt, prod
from pathlib import Path
import re

from experiments.tilted_trace_band import replay, search
from scripts.factor import primes_through


def directions(P, S, m, s, K, E, scale):
    """Enumerate one small row by its exact interval and residue for each a."""
    for a in range(1, scale*K + 1):
        lo = (S*a - scale*E + P - 1) // P
        hi = (S*a + scale*E) // P
        first = lo + (s*a - lo) % (12*m)
        for t in range(first, hi + 1, 12*m):
            yield a, t


def small():
    n, m, P = 2471519, 19*23, 2048
    factors, work, layout = search(n, m, True, P)
    assert factors == [1229, 2011]
    p, q = factors
    replay(n, m, p, q, layout)
    K, _, H, rows = layout
    j, S = p % m, isqrt(n)
    E = P*12*m // (K+1)
    s = (12*((j*j+1)*pow(12, -1, m) % m)-1)*pow(n, -1, 12*m) % (12*m)
    assert (S, K, E, j, s) == (1572, 260, 41148, 355, 553)
    assert (len(rows), H, rows[j]) == (396, 1, (19, 19, 61560))
    print(f"Small search found {p} × {q} in {len(rows)} rows, {work['row_gcds']} row gcds.")
    counts = []
    for scale in range(1, 5):
        pairs = list(directions(P, S, m, s, K, E, scale))
        clean = [(a, t) for a, t in pairs if gcd(a, 12*m) == 1]
        assert all((t*n-a*j*j) % m == 0 and (a+t*n) % 12 == 0 for a, t in pairs)
        if scale <= 3:
            assert all(t == a and a % 19 == 0 for a, t in pairs)
        else:
            assert (997, 721) in clean and gcd(997, 721) == 1
        counts.append((len(pairs), len(clean)))
    assert counts == [(4, 0), (9, 0), (13, 0), (29, 4)]
    print(f"Small row at scales 1 to 4 (all directions, unit denominators) {counts}")


def construct():
    primes = list(primes_through(293))
    m = 1705*prod(primes)//6
    selected = [r for r in primes if r >= 19]
    d = prod(selected[:32])
    K, P = 21*2**203, 2**1024
    E = P*(12*m)//(K+1)
    assert selected[31:33] == [167, 173] and d <= K < d*173
    R = 12*(m//d)
    s = 1 + 2*R
    assert R*d == 12*m and gcd(s, 12*m) == 1

    # Reuse the smaller prime of SeparatedProthExample.lean.
    p = 42127*2**1008 + 1
    assert pow(3, (p-1)//2, p) == p-1
    # q = 3 mod 4, q = 1 mod F, q*s = p mod m. Descend from the cap.
    F = 3**325
    start = 1 + 2*F
    q0 = start + 4*F*((p*pow(s, -1, m)-start)*pow(4*F, -1, m) % m)
    step = 4*F*m
    top = P-1 - (P-1-q0) % step
    for attempt in range(1000):
        q = top - step*attempt
        if any(q % r == 0 for r in primes) or pow(2, q-1, q) != 1:
            continue
        z = pow(3, (q-1)//F, q)
        cube = pow(z, F//3, q)
        if pow(cube, 3, q) == 1 and gcd(cube-1, q) == 1 and F*F >= q:
            break
    else:
        raise ValueError("No partial-order certificate in the construction budget")

    n, j = p*q, p % m
    assert attempt == 52 and P//2 <= p < q < P and n.bit_length() == 2048
    assert gcd(n, 12*m) == 1 and (n*s-j*j) % m == 0 and (n*s+1) % 12 == 0
    S = isqrt(n)
    assert (K+1)*(P-S)*d <= P*12*m
    assert (d-d*s) % (12*m) == 0
    scale = (P*R-1)//(K*(P-S)+E)
    assert scale == 46

    # Try t = a-R. The congruence is then 2*a = -1 mod d.
    limit = (scale+1)*K
    top_a = limit - (limit-(d-1)//2) % d
    for i in range(100):
        a = top_a - i*d
        t = a-R
        if gcd(a, 12*m) == 1 and abs(P*t-S*a) <= (scale+1)*E:
            break
    else:
        raise ValueError("No primitive direction in the construction budget")
    assert 0 < a <= limit and gcd(a, t) == 1
    assert (t*n-a*j*j) % m == 0 and (a+t*n) % 12 == 0
    print(f"Constructed a {n.bit_length()}-bit product, testing {attempt+1} candidates for q.")
    print(f"All 32 primes are forced through scale {scale}. Scale {scale+1} admits ({a}, {t}).")
    return dict(q=q, d=d, z=z, cube=cube, altA=a, altT=t)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=Path(__file__).resolve().parents[1]
                        / "PrimeFactors" / "TiltedDirection.lean")
    args = parser.parse_args()
    small()
    constants = construct()
    source = args.lean.read_text(encoding="utf-8")
    for name, value in constants.items():
        pattern = rf"^\s*(?:private\s+)?def\s+{name}\s*:\s*ℕ\s*:=\s*{value}\s*$"
        if not re.search(pattern, source, flags=re.MULTILINE):
            raise ValueError(f"{name} disagrees with {args.lean}")
    print("All six generated constants agree with the Lean source.")


if __name__ == "__main__":
    main()
