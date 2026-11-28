import PrimeFactors.QuotientStripPrimeWheel

/-!
# A full ratio scan after choosing one prime modulus per interval

For primitive weights each odd prime coprime to the input admits at least
one third of the weighted sums in a complete period. Combining that count
with the geometric tradeoff gives a bound on visits and shared square tests.
-/

namespace PrimeFactors.QuotientStripPrimeWheelCost

open QuotientStripPeakWheel QuotientStripPrimeWheel QuotientStripTraceWitnesses
open scoped Classical

/-- The chosen modulus and possible traces can change with each interval.
Repeated discriminants count once even across different choices of prime. -/
theorem bound {ι : Type*} (bins : Finset ι) {N M : ℕ} (np : 0<N) (mp : 0<M)
    (lo hi : ι→ℝ) (a b m : ι→ℕ)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i ∧ (a i).Coprime (b i))
    (moduli : ∀ i∈bins, (m i).Prime ∧ m i≠2 ∧ ¬m i∣N ∧ m i≤M)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    N≤1281593*bins.card^3*(3*(distinct bins N lo hi a b m).card+M)^2 := by
  let U := (distinct bins N lo hi a b m).card
  let C := 3*U+M
  have cp : 1≤C := by dsimp only [C]; omega
  have cap (i : ι) (im : i∈bins) :
      (liveLabels (Real.sqrt N) (lo i) (hi i) (a i) (b i)).card+1≤C := by
    obtain ⟨prime,odd,unit,size⟩ := moduli i im
    have interval := primitive_period prime odd unit (weights i im).2 (lo i) (hi i)
    have kept := retained_le_distinct bins np lo hi a b m im (valid i im).1 (valid i im).2.1 (weights i im).1
    exact interval.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 kept) size)
  have result := QuotientStripPeakCover.separate bins lo hi a b (K:=Real.sqrt (N:ℝ))
    (V:=(bins.card:ℝ)) (C:=(C:ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast np))
    (by exact_mod_cast cp) (le_refl _) valid (fun i im => (weights i im).1)
    (fun i im _ => by exact_mod_cast cap i im) covers
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at result
  exact_mod_cast result

set_option exponentiation.threshold 4096 in
/-- A prime as large as 2^405 may be chosen separately in each bin. -/
theorem at_405 {ι : Type*} (bins : Finset ι) {N : ℕ} (width : 2^2047≤N)
    (lo hi : ι→ℝ) (a b m : ι→ℕ)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i ∧ (a i).Coprime (b i))
    (moduli : ∀ i∈bins, (m i).Prime ∧ m i≠2 ∧ ¬m i∣N ∧ m i≤2^405)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^405<bins.card+(distinct bins N lo hi a b m).card := by
  let V := bins.card
  let U := (distinct bins N lo hi a b m).card
  let M : ℕ := 2^405
  have raw : N≤1281593*V^3*(3*U+M)^2 := bound bins
    ((by decide +kernel : 0<2^2047).trans_le width) (by positivity) lo hi a b m valid weights moduli covers
  by_contra! small
  change V+U≤M at small
  have total : 3*V+(3*U+M)≤4*M := by omega
  have power := (QuotientStripPeakCover.fifth (3*V) (3*U+M)).trans (Nat.pow_le_pow_left total 5)
  have high : 432*2^2047≤1281593*(4*M)^5 :=
    (Nat.mul_le_mul_left 432 (width.trans raw)).trans (by
      convert Nat.mul_le_mul_left 1281593 power using 1; ring)
  exact (by decide +kernel : ¬(432:ℕ)*2^2047≤1281593*(4*2^405)^5) high

end PrimeFactors.QuotientStripPrimeWheelCost
