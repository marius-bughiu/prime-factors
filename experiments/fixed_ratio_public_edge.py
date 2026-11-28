"""Replay one public 3:2 sum on the committed 2,048-bit mathematical controls."""

import json
from math import isqrt
from pathlib import Path

from scripts.factor import verify_file

FIXTURE = Path(__file__).resolve().parents[1] / "benchmarks/fixed-ratio-public-edge.json"
U = 1 << 1024
DENOMINATOR = 1 << 524
LOWER_NUMERATOR = 3 * (DENOMINATOR // 2) - 15 * (1 << 19)


def measure(n):
    """Evaluate the public window and its one label using only the product."""
    if n.bit_length() != 2048:
        raise ValueError("This window uses a 2,048-bit product.")
    lower_product = LOWER_NUMERATOR * n
    scaled_endpoint = U * U * DENOMINATOR
    if not lower_product < scaled_endpoint <= lower_product + n:
        return {"outcome": "outside-window", "square_tests": 0, "factors": []}

    label = 2 * U + (3 * n) // U + 1
    discriminant = label * label - 24 * n
    if discriminant < 0:
        return {"outcome": "negative-discriminant", "square_tests": 0, "factors": []}
    root = isqrt(discriminant)
    if root * root != discriminant:
        return {"outcome": "nonsquare", "square_tests": 1, "factors": []}

    p, p_remainder = divmod(label + root, 6)
    q, q_remainder = divmod(label - root, 4)
    if p_remainder or q_remainder or not 1 < p < q or p * q != n:
        return {"outcome": "square-without-split", "square_tests": 1, "factors": []}
    in_band = abs(2 * q - 3 * p) * (1 << 505) <= 30 * p
    return {"outcome": "split", "square_tests": 1, "factors": [str(p), str(q)],
            "direct_band": in_band}


def certify(results):
    """Tie the measured products and recovered integers to the kernel-checked controls."""
    hit_n, hit = results["dyadic-edge-hit"]
    shared_n, shared = results["dyadic-edge-same-larger"]
    miss_n, _ = results["dyadic-edge-nonsquare"]
    hit_p, hit_q = map(int, hit["factors"])
    shared_p, shared_q = map(int, shared["factors"])
    proof = FIXTURE.parents[1] / "build/site/proofs/fixed-ratio-public-edge.lean"
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(f"""import PrimeFactors.FixedRatioDyadicExample

namespace PrimeFactors.Generated.PublicEdge
open FixedRatioDyadicExample
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

private def split (n a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a*b=n ∧ FixedRatioPublicEdge.forcedLabel n=3*a+2*b

theorem controls :
    split {hit_n} {hit_p} {hit_q} ∧
    split {shared_n} {shared_p} {shared_q} ∧
    ¬IsSquare ((FixedRatioPublicEdge.forcedLabel {miss_n}:ℤ)^2-24*({miss_n}:ℤ)) := by
  have h : ({hit_n}:ℕ)=supplied := by decide +kernel
  have s : ({shared_n}:ℕ)=sameInput := by decide +kernel
  have m : ({miss_n}:ℕ)=missInput := by decide +kernel
  rw [h,s,show ({miss_n}:ℤ)=(missInput:ℤ) by exact_mod_cast m,m]
  constructor
  · rw [show ({hit_p}:ℕ)=p by decide +kernel,show ({hit_q}:ℕ)=q by decide +kernel]
    exact ⟨p_prime,q_prime,input_product.symm,input_product ▸ public_label⟩
  · rw [show ({shared_p}:ℕ)=sameP by decide +kernel,show ({shared_q}:ℕ)=q by decide +kernel]
    exact ⟨⟨sameP_prime,q_prime,same_product.symm,same_value⟩,miss_discriminant⟩

#print axioms controls
end PrimeFactors.Generated.PublicEdge
""")
    verify_file(proof, "PrimeFactors.Generated.PublicEdge.controls")


def main():
    results = {}
    for case in json.loads(FIXTURE.read_text()):
        n = int(case["n"])
        observed = measure(n)
        if observed != case["expected"]:
            raise ValueError(f"{case['id']} differs from the checked fixture: {observed}")
        results[case["id"]] = n, observed
        print(f"{case['id']}: {observed['outcome']}, {observed['square_tests']} square test")
    certify(results)


if __name__ == "__main__":
    main()
