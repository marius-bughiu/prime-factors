"""Compare the two public rational approximations used to select a quadratic row."""

from math import gcd, isqrt
from pathlib import Path

from experiments.continued_square import convergents
from scripts.factor import verify_file


def bracketing_rows(numerator, denominator, cap):
    """Last convergent in budget and first over budget, with signed remainder for each."""
    current = None
    count = 0
    for top, bottom in convergents(numerator, denominator):
        count += 1
        row = bottom, bottom*numerator - top*denominator
        if bottom > cap:
            if current is None:
                raise ValueError("No positive denominator fits the cap")
            return current, row, count
        current = row
    if current is None:
        raise ValueError("Expected a positive denominator")
    return current, None, count


def short_row(n, modulus, lane, scale):
    """Lift the leading coefficient and signed remainder to one integral quadratic row."""
    a, w = scale
    b = (-w * pow(lane, -1, modulus)) % modulus
    c = (w + lane*b) // modulus
    t, rem = divmod(modulus*w + a*lane*lane, n)
    if rem:
        raise ValueError("The chosen remainder does not lift")
    return a, b, c, t


def centered(n, modulus, lane, width, scale):
    a, b, c, t = short_row(n, modulus, lane, scale)
    direction = lane*lane + (modulus*width)**2
    parallel = lane*c + modulus*b*width*width
    shift = -((2*parallel+direction) // (2*direction))
    b += shift*modulus
    c += shift*lane
    if modulus**2*c - modulus*lane*b + a*lane**2 != t*n:
        raise ValueError("The quadratic row changed its encoded weights")
    return a, b, c, t


def compare(n, modulus, cap, lanes, *, exhaustive=False):
    """Each lane uses only n, its modulus and its representative."""
    large_inv = pow(modulus, -1, n)
    small_inv = pow(n, -1, modulus)
    counts = [0, 0]
    small_cache = {}
    selected = {}
    for j in lanes:
        if gcd(j, modulus) != 1 or 2*cap >= modulus or 2*cap*j*j >= n:
            raise ValueError("Expected a unit lane in the unique-minimum range")
        d = (-j*j * large_inv) % n
        s = (j*j * small_inv) % modulus
        if s not in small_cache:
            small_cache[s] = bracketing_rows(s, modulus, cap)
        (a, t), following, small_steps = small_cache[s]
        (old_a, old_w), _, large_steps = bracketing_rows(d, n, cap)
        if following is None:
            raise ValueError("Expected an adjacent row above the denominator cap")
        b, u = following
        if not (1 <= a <= cap < b and t*u <= 0 and abs(a*u-b*t) == modulus
                and (a*s-t) % modulus == 0 and (b*s-u) % modulus == 0):
            raise ValueError("Invalid adjacent-row certificate")
        w, rem = divmod(n*t-a*j*j, modulus)
        if rem or (old_a, old_w) != (a, w):
            raise ValueError("The two approximation methods disagree")
        if exhaustive:
            # At any fixed a, the minimum is attained by a residue on either side of zero.
            best = min((abs(n*t0-i*j*j), i, t0) for i in range(1, cap+1)
                       for t0 in ((i*s) % modulus, (i*s) % modulus-modulus))
            if best != (abs(modulus*w), a, t):
                raise ValueError("The exhaustive minimum disagrees")
        selected[j] = a, w, t, b, u
        counts[0] += small_steps
        counts[1] += large_steps
    shared = sum(steps for _, _, steps in small_cache.values())
    return selected, tuple(counts), (len(small_cache), shared)


def full_size_inputs():
    # A synthetic public product. This comparison checks setup only.
    n = ((1 << 1024)-1) * ((1 << 1024)-159)
    modulus = (1 << 409)+1
    while gcd(n, modulus) != 1:
        modulus += 2
    lanes = []
    for i in range(1, 33):
        j = i*modulus//33
        while gcd(j, modulus) != 1:
            j += 1
        lanes.append(j)
    return n, modulus, isqrt(modulus), lanes


def verify_sample(n, modulus, cap, rows):
    """Prove each proposed row globally optimal over that lane's bounded coefficients."""
    data = []
    for j, (a, _, t, b, u) in rows.items():
        s = j*j*pow(n, -1, modulus) % modulus
        data.append(f"⟨{j}, {a}, {s}, {t}, {b}, {u}⟩")
    source = f"""import PrimeFactors.BoundedSlopeMinimum

set_option maxRecDepth 8192
namespace PrimeFactors.Generated
open ProjectedResidualOrdering

private def N : ℕ := {n}
private def m : ℕ := {modulus}
private def K : ℕ := {cap}

private structure Sample where
  j : ℕ
  a : ℕ
  s : ℕ
  t : ℤ
  b : ℤ
  u : ℤ

private def samples : List Sample := [""" + ",\n  ".join(data) + """]

private def pass (r : Sample) : Bool := decide (
  r.s*N%m=r.j^2%m ∧ r.s.Coprime m ∧ 2*K*r.j^2<N ∧
  BoundedSlopeMinimum.check m r.s K r.a r.t r.b r.u=true)

theorem sampled_rows : samples.length=32 ∧ ∀ r∈samples,
    r.s*N%m=r.j^2%m ∧ ∀ v, Admissible K (r.s:ZMod m) v → (r.a,r.t)≠v →
      residual N r.j (r.a,r.t)<residual N r.j v := by
  refine ⟨by decide +kernel,?_⟩
  intro r mem
  have allRows : samples.all pass=true := by decide +kernel
  have ok := List.all_eq_true.mp allRows r mem
  obtain ⟨lane,cop,large,checked⟩ := of_decide_eq_true ok
  refine ⟨lane,?_⟩
  intro v ad ne
  have unit := (ZMod.isUnit_iff_coprime r.s m).mpr cop
  apply BoundedSlopeMinimum.checked_unique (s := (r.s : ℤ)) checked large (by decide +kernel)
  · simpa using unit
  · simpa using ad
  · exact ne

#print axioms sampled_rows
end PrimeFactors.Generated
"""
    proof = Path(__file__).resolve().parents[1] / "build/site/proofs/projected-row-sample-2048.lean"
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(source)
    verify_file(proof, "PrimeFactors.Generated.sampled_rows")


def main():
    n, m, cap, width = 16_000_580_003, 101, 10, 1252
    rows, counts, shared = compare(n, m, cap, range(1, m), exhaustive=True)
    a, w, t, _, _ = rows[13]
    row = centered(n, m, 13, width, (a, w))
    if row != (9, 22, -7_842_650, -5) or counts != (390, 390) or shared != (50, 195):
        raise ValueError("Unexpected medium-width control")
    a, b, c, t = row
    intercept = m*b-2*a*13
    giant = a+t*n+intercept
    # The known primes enter only after every public lane has been measured.
    p, q = 100_003, 160_001
    x = (p-13)//m
    baby, rem = divmod(a*x*x+b*x+c, p)
    divisor = gcd(pow(2, giant, n)-pow(2, m*m*baby, n), n)
    if rem or baby != 10 or divisor != p or p*q != n:
        raise ValueError("The local power collision disagrees with the control")
    print(f"{len(rows)} lanes, {shared[1]} shared small versus {counts[1]} full Euclidean divisions, "
          f"baby label {baby}, gcd {divisor}")
    m = 105
    lanes = [j for j in range(1, m) if gcd(j, m) == 1]
    _, counts, shared = compare(n, m, isqrt(m), lanes, exhaustive=True)
    if counts != (168, 168) or shared != (6, 21):
        raise ValueError("Unexpected square-class sharing at modulus 105")
    print(f"{len(lanes)} lanes, {shared[0]} distinct small slopes, {shared[1]} versus {counts[1]} Euclidean divisions")
    n, m, cap, lanes = full_size_inputs()
    rows, counts, shared = compare(n, m, cap, lanes)
    if counts != (1329, 1329):
        raise ValueError("Unexpected full-width Euclidean counts")
    verify_sample(n, m, cap, rows)
    print(f"{len(rows)} sampled lanes, {m.bit_length()}/{n.bit_length()}-bit denominators, "
          f"{counts} small/full Euclidean divisions")


if __name__ == "__main__":
    main()
