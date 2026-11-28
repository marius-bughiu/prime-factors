import PrimeFactors.QuotientStripPeakCover
import PrimeFactors.QuotientStripCoverScreen
import PrimeFactors.QuotientStripCoverDiscriminants
import PrimeFactors.QuotientStripWheelWindow

/-!
# Sharing square tests after a local factor-pair test

Each interval may choose its own positive modulus and keep only labels
compatible with an actual factor pair in that residue ring. The pair (1,N)
supplies one entire surviving class. The result charges each interval visit
and each distinct surviving integer discriminant across the full cover.
-/

namespace PrimeFactors.QuotientStripPeakWheel

open Finset QuotientStripTraceWitnesses QuotientStripCoverDiscriminants
open QuotientStripWheelWindow (LocalPair)
open scoped Classical

/-- One set of labels for an interval, after the exact modular factor-pair test. -/
noncomputable def retained (m N : ℕ) (lo hi : ℝ) (a b : ℕ) : Finset ℤ :=
  (liveLabels (Real.sqrt N) lo hi a b).filter (LocalPair m N (a,b))

/-- All different integer radicands from the retained labels, shared across bins. -/
noncomputable def distinct {ι : Type*} (bins : Finset ι) (N : ℕ) (lo hi : ι→ℝ)
    (a b m : ι→ℕ) : Finset ℤ :=
  bins.biUnion fun i => (retained (m i) N (lo i) (hi i) (a i) (b i)).image
    fun z => disc N (a i,b i,z)

/-- Even when the weights have a common factor with the modulus, the public
pair (1,N) supplies one retained label per complete period. -/
theorem period (m N a b : ℕ) (mp : 0<m) (lo hi : ℝ) :
    (liveLabels (Real.sqrt N) lo hi a b).card+1≤
      m*((retained m N lo hi a b).card+1) := by
  let r := (a:ℤ)+(N:ℤ)*b
  have sub : QuotientStripCoverScreen.survivors m r (Real.sqrt N) lo hi a b⊆retained m N lo hi a b := by
    intro z hz
    obtain ⟨live,same⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨live,QuotientStripWheelWindow.canonical_pair same⟩
  have base := QuotientStripCoverScreen.live_bound m mp r (Real.sqrt N) lo hi a b
  rw [Nat.add_comm 1] at base
  exact base.trans_le (Nat.mul_le_mul_left m (Nat.add_le_add_right (card_le_card sub) 1))

theorem retained_le_distinct {ι : Type*} (bins : Finset ι) {N : ℕ} (np : 0<N)
    (lo hi : ι→ℝ) (a b m : ι→ℕ) {i : ι} (im : i∈bins)
    (one : 1≤lo i) (order : lo i≤hi i) (w : 0<a i+b i) :
    (retained (m i) N (lo i) (hi i) (a i) (b i)).card≤(distinct bins N lo hi a b m).card := by
  apply card_le_card_of_injOn (fun z => disc N (a i,b i,z))
  · intro z hz
    exact mem_biUnion.mpr ⟨i,im,mem_image_of_mem _ hz⟩
  · exact (injOn_live np one order w).mono (filter_subset _ _)

/-- A general bound in terms of the modulus cap, total visits, and the exact
number of distinct surviving radicands. Each bin can select its own modulus. -/
theorem bound {ι : Type*} (bins : Finset ι) {N M : ℕ} (np : 0<N) (mp : 0<M)
    (lo hi : ι→ℝ) (a b m : ι→ℕ)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i) (moduli : ∀ i∈bins, 0<m i ∧ m i≤M)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    N≤1281593*bins.card^3*(M*((distinct bins N lo hi a b m).card+1))^2 := by
  let C := M*((distinct bins N lo hi a b m).card+1)
  have cp : 1≤C := Nat.mul_pos mp (by omega)
  have result := QuotientStripPeakCover.separate bins lo hi a b (K:=Real.sqrt (N:ℝ)) (V:=(bins.card:ℝ)) (C:=(C:ℝ))
    (Real.sqrt_pos.mpr (by exact_mod_cast np)) (by exact_mod_cast cp) (le_refl _) valid weights
    (fun i im _ => by
      exact_mod_cast (period (m i) N (a i) (b i) (moduli i im).1 (lo i) (hi i)).trans
        (Nat.mul_le_mul (moduli i im).2 (Nat.add_le_add_right (retained_le_distinct bins np lo hi a b m im
          (valid i im).1 (valid i im).2.1 (weights i im)) 1))) covers
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at result
  exact_mod_cast result

/-- A numerical budget check for any positive modulus cap and joint cost. -/
theorem exceeds {ι : Type*} (bins : Finset ι) {N M T : ℕ} (np : 0<N) (mp : 0<M)
    (lo hi : ι→ℝ) (a b m : ι→ℕ)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i) (moduli : ∀ i∈bins, 0<m i ∧ m i≤M)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i))
    (large : 1281593*M^2*(T+1)^5 < 16*N) :
    T<bins.card+(distinct bins N lo hi a b m).card := by
  let V := bins.card
  let C := (distinct bins N lo hi a b m).card+1
  have raw : N≤1281593*V^3*(M*C)^2 := bound bins np mp lo hi a b m valid weights moduli covers
  have five := QuotientStripPeakCover.fifth V C
  by_contra! small
  have small' : V+C≤T+1 := by dsimp only [V,C]; omega
  have bound' := Nat.mul_le_mul_left (1281593*M^2) (five.trans (Nat.pow_le_pow_left small' 5))
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 16 raw).trans (by convert bound' using 1; ring))) large

set_option exponentiation.threshold 4096 in
/-- A 64-bit modulus cap still leaves more than 2^380 combined visits and
distinct square-test inputs for any complete 2,048-bit cover. -/
theorem at_64 {ι : Type*} (bins : Finset ι) {N : ℕ} (width : 2^2047≤N)
    (lo hi : ι→ℝ) (a b m : ι→ℕ)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i) (moduli : ∀ i∈bins, 0<m i ∧ m i≤2^64)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^380<bins.card+(distinct bins N lo hi a b m).card :=
  exceeds bins ((by decide +kernel : 0<2^2047).trans_le width) (by positivity)
    lo hi a b m valid weights moduli covers
    ((by decide +kernel : 1281593*((2:ℕ)^64)^2*(2^380+1)^5<16*2^2047).trans_le
      (Nat.mul_le_mul_left 16 width))

end PrimeFactors.QuotientStripPeakWheel
