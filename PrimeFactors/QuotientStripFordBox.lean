import PrimeFactors.QuotientStripMultiplierSupport
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! # A squarefree divisor interval inside the balanced multiplier support

Ford's lower bound in the proof of Corollary 4 counts squarefree integers in
(3Q²/10,9Q²/25] having a divisor in (Q/2,3Q/5]. Both that divisor and its
complement are close enough to form an admissible coprime multiplier pair.
This module proves the finite containment. Ford's analytic estimate is external.
-/
namespace PrimeFactors.QuotientStripFordBox

open Finset

noncomputable def lowerBox (Q : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (Q^2)).filter fun k => Squarefree k ∧ 3*Q^2<10*k ∧ 25*k≤9*Q^2 ∧
    ∃ d∈k.divisors, Q<2*d ∧ 5*d≤3*Q

theorem factors {k Q : ℕ} (hk : k∈lowerBox Q) :
    1≤k ∧ k≤Q^2 ∧ ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b ∧ a.Coprime b := by
  classical
  obtain ⟨mem,free,lower,upper,d,div,dl,du⟩ := mem_filter.mp hk
  obtain ⟨one,cap⟩ := mem_Icc.mp mem
  obtain ⟨e,he⟩ := (Nat.mem_divisors.mp div).1
  have dp : 0<d := by omega
  rw [he] at lower upper free
  have a : d≤2*e := by
    by_contra! bad
    nlinarith only [Nat.mul_self_le_mul_self du, Nat.mul_lt_mul_of_pos_left bad dp,lower]
  have b : e≤2*d := by
    by_contra! bad
    nlinarith only [Nat.mul_self_lt_mul_self dl,Nat.mul_lt_mul_of_pos_left bad dp,upper]
  have cop := Nat.coprime_of_squarefree_mul free
  refine ⟨one,cap,?_⟩
  rcases le_total e d with le|le
  · exact ⟨d,e,he.symm,le,a,cop⟩
  · exact ⟨e,d,(Nat.mul_comm ..).trans he.symm,le,b,cop.symm⟩

open QuotientStripMultiplierSupport

theorem box_subset {Q K : ℕ} (fit : Q^2≤K) :
    lowerBox Q ⊆ primitiveSupport K := by
  intro k hk
  obtain ⟨lo,cap,pair⟩ := factors hk
  exact mem_primitiveSupport.mpr ⟨lo,cap.trans fit,pair⟩

/-- One row in the unguarded generator, with multiplicities retained across rows. -/
noncomputable def heapRow (K b : ℕ) : Finset ℕ :=
  (Icc b (2*b)).filter (fun a => b.Coprime a ∧ a*b≤K)

/-- Whenever a whole row fits, it contains a complete reduced residue system modulo b. -/
theorem full_row {K b : ℕ} (fit : 2*b^2≤K) : b.totient ≤ (heapRow K b).card := by
  rw [← Nat.filter_coprime_Ico_eq_totient b b]
  apply card_le_card
  intro a ha
  obtain ⟨bounds,co⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ico.mp bounds
  have bound : a≤2*b := by omega
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,bound⟩,co,
    (Nat.mul_le_mul_right b bound).trans (by nlinarith only [fit])⟩

/-- Each row visit costs work before duplicate products from different rows are merged.
The known quadratic order of the summatory totient therefore gives a linear lower
bound on pair visits for a complete unguarded sweep through multiplier K. -/
theorem full_rows_cost {Q K : ℕ} (fit : 2*Q^2≤K) :
    ∑ b ∈ Icc 1 Q, b.totient ≤ ∑ b ∈ Icc 1 Q, (heapRow K b).card := by
  apply sum_le_sum
  intro b hb
  exact full_row ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (mem_Icc.mp hb).2 2)).trans fit)

/-- Ford estimates both bounding sets externally. This finite comparison is unconditional. -/
theorem sandwich (K : ℕ) :
    (lowerBox K.sqrt).card ≤ (primitiveSupport K).card ∧
    (primitiveSupport K).card ≤ (table (2*K).sqrt).card :=
  ⟨card_le_card (box_subset (Nat.sqrt_le' K)), card_le_card
    ((primitiveSupport_subset_supported K).trans (supported_subset_table K))⟩

end PrimeFactors.QuotientStripFordBox
