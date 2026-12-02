import PrimeFactors.OddPrefixSineDistance
import PrimeFactors.OddPrefixSineSites

/-! # A positive erasure tolerance for actual odd-prime half grids -/

namespace PrimeFactors.OddPrefixLinearDistance
open Finset OddPrefixShiftKernel

/-- At fixed product, inequivalent pairs differ on strictly more than 1/32
of the positive half-grid sites. -/
theorem fixed_product {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ)
    (prod : a*b=c*e) (distinct : ¬Equivalent a b c e) :
    l ≤ 64*((Icc 1 (l/2)).filter (fun j : ℕ=>column a j+column b j≠column c j+column e j)).card := by
  have bound:=OddPrefixSineDistance.negative_count lo a b c e prod distinct
  rw [OddPrefixSineSites.negative_sites lo] at bound
  omega

open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

/-- A column disagreement forces a difference between the two supplied
Jacobi readings whenever the public product remainders coincide. -/
theorem measured_subset {l p q c e : ℕ} [Fact l.Prime] (lo : Odd l)
    (pp : p.Prime) (qp : q.Prime) (cp : c.Prime) (ep : e.Prime) (pq : p≠q) (ce : c≠e)
    (po : Odd p) (qo : Odd q) (co : Odd c) (eo : Odd e)
    (pc : p.Coprime l) (qc : q.Coprime l) (cc : c.Coprime l) (ec : e.Coprime l)
    (prod : p*q ≡ c*e [MOD l*2]) :
    ((Icc 1 (l/2)).filter (fun j : ℕ =>
      column (ZMod.unitOfCoprime p pc) j + column (ZMod.unitOfCoprime q qc) j ≠
      column (ZMod.unitOfCoprime c cc) j + column (ZMod.unitOfCoprime e ec) j)) ⊆
    ((Icc 1 (l/2)).filter (fun j : ℕ =>
      (JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit) ≠
      (JacobiEighthParity.characterSum (c*e) (j*(c*e)/l):Bit))) := by
  intro j hj
  obtain ⟨ji,dis⟩:=mem_filter.mp hj
  refine mem_filter.mpr ⟨ji,fun eq=>dis ?_⟩
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq,
    FiniteRationalPrefixAmbiguity.raw_four_floors cp ep ce,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j] at eq
  linear_combination eq + OddPrimePrefixRecovery.floor_column lo po pc j +
    OddPrimePrefixRecovery.floor_column lo qo qc j - OddPrimePrefixRecovery.floor_column lo co cc j -
    OddPrimePrefixRecovery.floor_column lo eo ec j

/-- At fixed public product residue modulo twice the denominator, the same
lower bound counts the actual inclusive Jacobi-prefix parity disagreements. -/
theorem measured {l p q c e : ℕ} [Fact l.Prime] (lo : Odd l)
    (pp : p.Prime) (qp : q.Prime) (cp : c.Prime) (ep : e.Prime) (pq : p≠q) (ce : c≠e)
    (po : Odd p) (qo : Odd q) (co : Odd c) (eo : Odd e)
    (pc : p.Coprime l) (qc : q.Coprime l) (cc : c.Coprime l) (ec : e.Coprime l)
    (prod : p*q ≡ c*e [MOD l*2]) (distinct : ¬Equivalent
      (ZMod.unitOfCoprime p pc) (ZMod.unitOfCoprime q qc)
      (ZMod.unitOfCoprime c cc) (ZMod.unitOfCoprime e ec)) :
    l ≤ 64*((Icc 1 (l/2)).filter (fun j : ℕ=>
      (JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit) ≠
      (JacobiEighthParity.characterSum (c*e) (j*(c*e)/l):Bit))).card := by
  classical
  have product : ZMod.unitOfCoprime p pc*ZMod.unitOfCoprime q qc =
      ZMod.unitOfCoprime c cc*ZMod.unitOfCoprime e ec := by
    apply Units.ext
    simp only [Units.val_mul,ZMod.coe_unitOfCoprime,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (prod.of_dvd (dvd_mul_right l 2))
  exact (fixed_product lo _ _ _ _ product distinct).trans
    (Nat.mul_le_mul_left 64 (card_le_card (measured_subset lo pp qp cp ep pq ce po qo co eo pc qc cc ec prod)))

end PrimeFactors.OddPrefixLinearDistance
