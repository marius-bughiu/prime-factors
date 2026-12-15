"""Cross-check four public collision searches on a predeclared small prime-pair cohort."""

from collections import Counter
from math import gcd
from pathlib import Path

from experiments.collision_sign_orbits import CAP, M, public_search
from experiments.collision_vertex_orbits import vertex_search
from experiments.projected_collision_rows import bracketing_rows
from scripts.factor import primes_through, verify_file


def usable_at_seven(n):
    inv = pow(n, -1, M)
    slopes = {j*j*inv % M for j in range(1, M) if gcd(j, M) == 1}
    return all(bracketing_rows(s, M, CAP)[0][0] % 7 for s in slopes)


def verify_products(results, proof_name="vertex-cohort-255.lean", *, expected_count=255):
    """Kernel-check all splits together, proving each distinct prime just once."""
    factors = sorted({v for _, pair in results for v in pair})
    rows = ",\n  ".join(f"({n}, {p}, {q})" for n, (p, q) in results)
    alternatives = " | ".join("rfl" for _ in factors)
    source = f"""import PrimeFactors.Certificate
import Mathlib.Tactic.NormNum.Prime

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace PrimeFactors.Generated

private def primes : List ℕ := {factors}
private def products : List (ℕ × ℕ × ℕ) := [{rows}]

private theorem prime_mem {{p : ℕ}} (h : p ∈ primes) : Nat.Prime p := by
  simp [primes] at h
  rcases h with {alternatives} <;> norm_num

private def pass (v : ℕ × ℕ × ℕ) : Bool := decide (
  v.2.1*v.2.2=v.1 ∧ v.2.1∈primes ∧ v.2.2∈primes)

theorem cohort : products.length={expected_count} ∧ (products.map Prod.fst).Nodup ∧
    ∀ v∈products, ExactFactorization v.1 [v.2.1,v.2.2] := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro v mem
  have allRows : products.all pass=true := by decide +kernel
  obtain ⟨eq,hp,hq⟩ := of_decide_eq_true (List.all_eq_true.mp allRows v mem)
  refine ⟨by simpa using eq,?_⟩
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact prime_mem hp
  · exact prime_mem hq

#print axioms cohort
end PrimeFactors.Generated
"""
    proof = Path(__file__).resolve().parents[1] / "build/site/proofs" / proof_name
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(source)
    verify_file(proof, "PrimeFactors.Generated.cohort")


def main():
    primes = primes_through(160100)
    smaller = [p for p in primes if 100000 < p < 100200]
    larger = [q for q in primes if 159900 < q < 160100]
    counts = [Counter() for _ in range(4)]
    results = []
    all_products = [0]*4
    all_fallbacks = [0]*4
    all_equal = [0]*4
    total = used = 0
    for p in smaller:
        for q in larger:
            n = p*q
            total += 1
            eligible = usable_at_seven(n)
            used += eligible
            centered, signed = public_search(False, n), public_search(True, n)
            arms = [centered, signed, vertex_search(False, n) if eligible else centered,
                    vertex_search(True, n) if eligible else signed]
            results.append((n, arms[-1]["factors"]))
            for idx, (run, tally) in enumerate(zip(arms, counts)):
                if run["factors"] != [p, q]:
                    raise ValueError(f"{n}: unresolved factors {run['factors']}")
                work = run["counts"]
                cost = sum(work[k] for k in ("giants", "baby_powers", "rolling", "batch_products"))
                all_products[idx] += cost
                all_fallbacks[idx] += work["fallback_gcds"]
                all_equal[idx] += work["equal_residues"]
                if not eligible:
                    continue
                tally["gcd_splits"] += run["gcd_factors"] == [p, q]
                tally["products"] += cost
                for key in ("batch_gcds", "fallback_gcds", "equal_residues"):
                    tally[key] += work[key]
    if (total, used) != (255, 125):
        raise ValueError(f"Unexpected cohort or usable population: {total}, {used}")
    products = [3911609, 3845989, 2857780, 2786978]
    fallbacks = [40626, 40758, 20042, 20042]
    for name, tally, mults, single_gcds in zip(
            ("Centered", "Signed", "Vertex", "Signed vertex"), counts, products, fallbacks):
        if (tally["gcd_splits"], tally["products"], tally["batch_gcds"],
                tally["fallback_gcds"], tally["equal_residues"]) != (121, mults, 6000, single_gcds, 19):
            raise ValueError(f"{name}: unexpected cohort counts {tally}")
        print(f"{name}: 125/125 splits, 121 by gcd alone, {mults} modular products, "
              f"6000 batch gcds, {single_gcds} individual gcds and 19 equal-power tests")
    if (all_products != [8201136, 8068388, 7147307, 7009377]
            or all_fallbacks != [133433, 133847, 112849, 113131] or all_equal != [89]*4):
        raise ValueError("Unexpected complete-cohort operation counts")
    print(f"All {total} recovered by all four policies. Modular products {all_products}, "
          f"individual gcds {all_fallbacks}, equal-power tests {all_equal}.")
    verify_products(results)


if __name__ == "__main__":
    main()
