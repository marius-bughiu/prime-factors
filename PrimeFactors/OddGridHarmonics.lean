import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Even

/-! # The short odd integer relations in an odd-prime grid comparison -/

namespace PrimeFactors.OddGridHarmonics

/-- All signed odd multipliers between `-R` and `R`, inclusively. -/
noncomputable def harmonics (R : ℕ) : Finset ℤ := (Finset.Icc (-(R:ℤ)) R).filter Odd

theorem mem_harmonics {R : ℕ} {i : ℤ} :
    i∈harmonics R ↔ (-(R:ℤ) ≤ i ∧ i ≤ (R:ℤ)) ∧ Odd i := by
  simp [harmonics]

/-- Every four-tuple of short signed odd multipliers has nonzero combined
additive frequency. The condition places no restriction on even multipliers. -/
def NoRelation {l : ℕ} (R : ℕ) (a b c e : ZMod l) : Prop :=
  ∀ i j k m : ℤ, i∈harmonics R → j∈harmonics R → k∈harmonics R → m∈harmonics R →
    (i:ZMod l)*a+(j:ZMod l)*b+(k:ZMod l)*c+(m:ZMod l)*e ≠ 0

end PrimeFactors.OddGridHarmonics
