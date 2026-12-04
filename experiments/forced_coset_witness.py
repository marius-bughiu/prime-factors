"""Replay a forced row in one small control and two public 2,048-bit fixtures."""

import json
from math import gcd, isqrt
from pathlib import Path

from scripts.factor import verify_file


ROOT = Path(__file__).resolve().parents[1]
FULL_IDS = ("quartic-first-midpoint-2048", "separated-proth-midpoint-one-step-2048")


def choose_lane(n, companion, e, root):
    """Lift a root mod the companion to a unit that misses the target mod seven."""
    digit = next(k for k in (1, 2) if (k*k-e*n) % 7)
    j = root+companion*((digit-root)*pow(companion, -1, 7) % 7)
    assert 0 <= j < 7*companion and gcd(j, 7*companion) == 1
    assert (j*j-e*n) % companion == 0 and (j*j-e*n) % 7
    return j


def large_witness(n):
    companion = 5**175
    e = next(k for k in (1, 2) if k*n % 5 in (1, 4))
    root = next(j for j in range(1, 5) if (j*j-e*n) % 5 == 0)
    digits = 1
    while digits < 175:
        digits = min(2*digits, 175)
        modulus = 5**digits
        root = (root-(root*root-e*n)*pow(2*root, -1, modulus)) % modulus
    return companion, e, choose_lane(n, companion, e, root)


def check_small(n):
    companion = 10007
    m = 7*companion
    cap = isqrt(m)
    e, root = next((e, j) for e in range(1, 100) for j in range(1, companion)
                   if (j*j-e*n) % companion == 0)
    j = choose_lane(n, companion, e, root)
    slope = j*j*pow(n, -1, m) % m
    rows = []
    for a in range(1, cap+1):
        t = (a*slope + m//2) % m - m//2
        rows.append((abs(t), a, t))
    rows.sort()
    assert rows[0] == (7*e, 7, 7*e) and rows[1][0] > 7*e
    usable = min(row for row in rows if row[1] % 7)
    assert usable[0] >= companion-cap*e
    print(f"Small control {n}, lane {j}, e={e}, optimum {rows[0][1:]}, best usable {usable[1:]}.")


def source(n, companion, e, j, name):
    cap = isqrt(7*companion)
    return f"""import PrimeFactors.DegenerateCosetWindow

namespace PrimeFactors.Generated
open QuadraticCollisionRows DegenerateCosetWindow
set_option exponentiation.threshold 4096
private def N : ℤ := {n}
private def T : ℤ := {companion}
private def j : ℤ := {j}
private def K : ℤ := {cap}

theorem {name} :
    (2^2047 ≤ N ∧ N < 2^2048 ∧ 2^409 ≤ 7*T ∧ 7*T < 2^410 ∧ K^2≤7*T ∧ 7*T<(K+1)^2) ∧
    (∃ b c, Encodes N (7*T) j 7 b c {7*e}) ∧
    (∀ a b c t, 0<a → a≤K → Encodes N (7*T) j a b c t → |t|≤{7*e} → a=7 ∧ t={7*e}) ∧
    (∀ a b c t, 0<a → a≤K → ¬7∣a → Encodes N (7*T) j a b c t → 2^405 < |t|) := by
  obtain ⟨_,row,_,unique,gap⟩ := full_width (T:=T) (N:=N) (j:=j) (e:={e}) (K:=K)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel)
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel) (by decide +kernel)
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel)
  exact ⟨by decide +kernel,row,unique,gap⟩

#print axioms {name}
end PrimeFactors.Generated
"""


def main():
    cases = {case["id"]: int(case["n"]) for case in json.loads((ROOT/"benchmarks/cases.json").read_text())}
    check_small(15993579793)
    proofs = ROOT/"build/site/proofs"
    proofs.mkdir(parents=True, exist_ok=True)
    for case_id, name, filename in zip(FULL_IDS, ("squareClassOne", "squareClassTwo"),
                                       ("forced-coset-one-2048.lean", "forced-coset-two-2048.lean")):
        n = cases[case_id]
        companion, e, j = large_witness(n)
        assert e == (1 if name == "squareClassOne" else 2)
        path = proofs/filename
        path.write_text(source(n, companion, e, j, name))
        verify_file(path, f"PrimeFactors.Generated.{name}")
        print(f"{case_id}, {n.bit_length()} bits, { (7*companion).bit_length()}-bit modulus,"
              f" e={e}, unique shortest row (7,{7*e}), usable error >2^405.")


if __name__ == "__main__":
    main()
