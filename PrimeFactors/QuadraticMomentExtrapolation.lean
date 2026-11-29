import PrimeFactors.QuadraticMomentPolynomial
import PrimeFactors.EvenMomentHigherDifferences
import PrimeFactors.EvenMomentNewtonReadings

/-! # Extrapolating actual quadratic Bernoulli readings modulo a power of two

Higher differences and integer-valued polynomials constrain the two
entire sequences of negative even values. All congruences are on their
native character periods. -/

namespace PrimeFactors.QuadraticMomentExtrapolation

open Finset NegativeEightTamePair PeriodicMomentCongruence QuadraticEvenMomentCongruences
open QuadraticMomentPolynomial EvenMomentNewtonReadings
open scoped Polynomial

noncomputable section

private noncomputable abbrev differencePoly (r : ℕ) : Polynomial ℤ := (Polynomial.X+Polynomial.C (-1:ℤ))^r

private theorem coefficient_eq (F : ℕ → ℚ) (r : ℕ) :
    shifted (differencePoly r) F 0 = coefficient F r := by
  change (differencePoly r).sum (fun i z => (z:ℚ)*F (0+i)) = _
  rw [Polynomial.sum_over_range _ (by simp),coefficient_samples]
  simp only [differencePoly,Polynomial.natDegree_pow_X_add_C,Polynomial.coeff_X_add_C_pow,
    zsmul_eq_mul,zero_add]

private theorem difference_weight (U r v : ℕ) (c w : ℕ → ℤ) :
    weighted (differencePoly r) U v c w = EvenMomentHigherDifferences.menu U r v c w := by
  simp only [weighted,differencePoly,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,EvenMomentHigherDifferences.menu,EvenMomentHigherDifferences.factor]
  apply sum_congr rfl
  intro j _
  ring

/-- Actual normalized Bernoulli values satisfy the Newton coefficient bounds.
The statement includes order zero and only uses the given denominator N. -/
theorem coefficients {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (r : ℕ) :
    let F:=values 4 N c4
    let G:=values 8 N c8
    coefficient F r∈multiples (3*r+1) ∧ coefficient G r∈multiples (3*r+1) ∧
      coefficient (F+G) r∈multiples (4*r+2) := by
  let k:=4*r+3
  let w:=weightAt (2^k) N
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have cop := (Nat.coprime_two_right.mpr odd).pow_right k
  have prec : 3≤k := by dsimp [k]; omega
  have le : 4*r+2≤k := by dsimp [k]; omega
  obtain ⟨m4,m8,mSum⟩ := EvenMomentHigherDifferences.menu_bounds (v:=0) prec le w
    (fun _ lt _ => weightAt_neg cop one ns lt.le)
  obtain ⟨h4,h8⟩ := branches one ns prec (differencePoly r) 0
  simp only [coefficient_eq,difference_weight] at h4 h8
  dsimp only
  refine ⟨remove_menu odd (by omega) h4 m4,remove_menu odd (by omega) h8 m8,?_⟩
  apply remove_menu odd le _ mSum
  rw [coefficient_add,Int.cast_add]
  convert (multiples k).add_mem h4 h8 using 1
  ring

/-- At 32-bit precision, a total of 304 binary digits suffices for the full
two sequences on all even orders. The initial readings still have to be acquired. -/
theorem words_32 {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) :
    ∃ a : Code 32 11 (fun r => 3*r+1), ∃ b : Code 32 8 (fun r => 4*r+2), ∀ t,
      values 4 N c4 t-decode a t∈multiples 32 ∧
      values 8 N c8 t-(decode b t-decode a t)∈multiples 32 :=
  paired_32 _ _ (fun r => (coefficients one ns r).1) (fun r => (coefficients one ns r).2.2)

end

end PrimeFactors.QuadraticMomentExtrapolation
