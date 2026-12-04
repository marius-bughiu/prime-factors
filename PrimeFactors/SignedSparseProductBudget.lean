import PrimeFactors.SignedBinaryWeight
import PrimeFactors.SignedSparseCodeBound

/-! # A product-only bound for labelled sparse factors

The target digits, their positions, and their number are obtained directly
from the product. If the factor digit counts are `k` and `l`, the target
has at most `k*l` digits. Bounding the finite code alphabet consequently
gives a count independent of all bit positions and of the value of the
product. The bound counts possible arrays and does not price their recovery. -/

namespace PrimeFactors.SignedSparseProductBudget
open Finset SignedSparseRigidity SignedSparseCodeBound
open SignedBinaryWeight (Digit target)

variable {k l N : ℕ}

/-- The public nonadjacent signed expansion, indexed by its list positions. -/
noncomputable def targetDigits (N : ℕ) : Digits (Fin (target N).length) where
  support := univ
  exponent i := ((target N)[i.val]).1
  sign i := SignedBinaryWeight.sign ((target N)[i.val]).2
  distinct := by
    intro i _ j _ eq
    apply Fin.ext
    have hi : i.val<((target N).map Prod.fst).length := by simp
    have hj : j.val<((target N).map Prod.fst).length := by simp
    apply ((SignedBinaryWeight.target_distinct N).getElem_inj_iff (hi:=hi) (hj:=hj)).mp
    simpa only [List.getElem_map] using eq
  signed := by
    intro i _
    cases h : ((target N)[i.val]).2 <;> simp [SignedBinaryWeight.sign,h]

@[simp] theorem target_card (N : ℕ) : (targetDigits N).support.card=(target N).length := by
  simp [targetDigits]

theorem target_value (N : ℕ) : ∑ i∈(targetDigits N).support, (targetDigits N).term i=(N:ℤ) := by
  have asList : List.ofFn (fun i : Fin (target N).length => (targetDigits N).term i) =
      (target N).map SignedBinaryWeight.term := by
    calc
      _ = (List.ofFn (fun i : Fin (target N).length => (target N)[i.val])).map SignedBinaryWeight.term := by
        rw [List.map_ofFn]
        rfl
      _ = _ := by rw [List.ofFn_getElem]
  calc
    _ = (List.ofFn (fun i : Fin (target N).length => (targetDigits N).term i)).sum := (Fin.sum_ofFn _).symm
    _ = _ := by rw [asList]; exact (SignedBinaryWeight.target_spec N).1

/-- Translate the labelled factor digits into the signed lists used to bound
the canonical target weight. Each index of the factor is a genuine digit. -/
def factorWord (P : Digits (Fin k)) : List Digit :=
  List.ofFn fun i => (P.exponent i,decide (P.sign i=1))

theorem factor_word_value (P : Digits (Fin k)) (full : P.support=univ) :
    SignedBinaryWeight.value (factorWord P)=∑ i∈P.support, P.term i := by
  rw [full,SignedBinaryWeight.value,factorWord,List.map_ofFn,Fin.sum_ofFn]
  apply sum_congr rfl
  intro i hi
  rcases P.signed i (full ▸ hi) with pos|neg <;>
    simp [Function.comp_def,SignedBinaryWeight.term,SignedBinaryWeight.sign,Digits.term, *]

/-- A representation witness for the true target costs at most one target
digit per pair of factor digits, independently of collisions in the product. -/
theorem occurrence_budget {x : Assignment k l} (hx : Realizes (targetDigits N) x) :
    (target N).length≤k*l := by
  obtain ⟨P,Q,hP,hQ,_,_,product⟩ := hx
  have hv : SignedBinaryWeight.value (factorWord P)*SignedBinaryWeight.value (factorWord Q)=N := by
    rw [factor_word_value P hP,factor_word_value Q hQ,product,target_value]
  simpa [factorWord] using SignedBinaryWeight.product_budget (factorWord P) (factorWord Q) hv

/-- Arithmetic formulation of the witness condition, using only the factor
digits and the integer product instead of a separately supplied target. -/
theorem realizes_iff (x : Assignment k l) : Realizes (targetDigits N) x ↔
    ∃ (P : Digits (Fin k)) (Q : Digits (Fin l)),
      P.support=univ ∧ Q.support=univ ∧ P.exponent=x.1 ∧ Q.exponent=x.2 ∧
      (∑ i∈P.support, P.term i)*(∑ j∈Q.support, Q.term j)=(N:ℤ) := by
  simp only [Realizes,target_value]

/-- Any target whose computed digit count exceeds the budget rules out
this pair of factor digit counts. -/
theorem overweight {x : Assignment k l} (large : k*l<(target N).length) :
    ¬Realizes (targetDigits N) x := fun hx => Nat.not_le_of_lt large (occurrence_budget hx)

/-- With one labelled first-factor exponent fixed, this bound depends only
on the two factor digit counts. It also covers products admitting no such
factorization, whose solution set is empty. -/
theorem population (N : ℕ) (i₀ : Fin k) (j₀ : Fin l) (a : ℕ) :
    Finite (Solutions (targetDigits N) i₀ a l) ∧ Nat.card (Solutions (targetDigits N) i₀ a l) ≤
      ((2*k*l)*max 1 (2*k*l-1))^(2*k*l) := by
  classical
  obtain ⟨finite,count⟩ := SignedSparseCodeBound.population (targetDigits N) i₀ j₀ a
  refine ⟨finite,?_⟩
  rcases isEmpty_or_nonempty (Solutions (targetDigits N) i₀ a l) with empty|inhabited
  · rw [Nat.card_eq_zero.mpr (.inl empty)]
    exact Nat.zero_le _
  · obtain ⟨x⟩ := inhabited
    have small := occurrence_budget x.property.1
    have length : k*l+(target N).length≤2*k*l := by rw [Nat.mul_assoc]; omega
    simp only [target_card] at count
    have alphabet := Nat.mul_le_mul length (max_le_max_left 1 (Nat.sub_le_sub_right length 1))
    have pos : 0<(2*k*l)*max 1 (2*k*l-1) := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.zero_lt_of_lt i₀.isLt))
        (Nat.zero_lt_of_lt j₀.isLt)) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    exact count.trans ((Nat.pow_le_pow_left alphabet _).trans (Nat.pow_le_pow_right pos length))

/-- The extra factor charges both sets of signs, including patterns that
do not represent the product. -/
theorem signed_records (N : ℕ) (i₀ : Fin k) (j₀ : Fin l) (a : ℕ) :
    Nat.card (Solutions (targetDigits N) i₀ a l × ((Fin k → Bool) × (Fin l → Bool))) ≤
      ((2*k*l)*max 1 (2*k*l-1))^(2*k*l)*2^(k+l) := by
  obtain ⟨_,bound⟩ := population N i₀ j₀ a
  rw [Nat.card_prod,Nat.card_prod]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_add] using Nat.mul_le_mul_right (2^k*2^l) bound

end PrimeFactors.SignedSparseProductBudget
