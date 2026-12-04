import PrimeFactors.CubicRootPolynomialHeight
import PrimeFactors.CubicRationalFormulaSupport
import PrimeFactors.SquareRootPolynomialFormula

/-! A fixed ratio of two integer polynomials in the public product and a
supplied cubic root has mixed local orientations only on divisors of one
fixed positive integer. Its coefficients need no access to the factorization. -/
namespace PrimeFactors.CubicProductFormula

open CubicBaseAgreement CubicRootPolynomialHeight CubicRationalFormulaSupport
open SquareRootPolynomialFormula (Formula value specialized)

noncomputable def pair (P : Formula) : ℤ × ℤ :=
  (constant (specialized P),linear (specialized P))

noncomputable def obstruction (P Q : Formula) : ℤ :=
  CubicRationalFormulaSupport.directNorm (pair P) (pair Q) * conjugateNorm (pair P) (pair Q)

theorem reduce (P : Formula) {N : ℕ} {r : ℤ} (root : RootAt N r) :
    (value P N r : ZMod N) = ((eval (pair P) r : ℤ):ZMod N) :=
  (SquareRootPolynomialFormula.reduce (dvd_refl N) P r).trans (reduce_mod root _)

private theorem unit_abs (N : ℕ) (z : ℤ) : IsUnit (z:ZMod N) ↔ N.Coprime z.natAbs := by
  rw [Nat.coprime_comm,←ZMod.isUnit_iff_coprime]
  cases z with
  | ofNat a => simp
  | negSucc a => rw [Int.cast_negSucc,Int.natAbs_negSucc,IsUnit.neg_iff]

/-- The denominator is required to be invertible. The hypothesis on the
output says it is the actual modular value of the proposed rational recipe. -/
theorem support (P Q : Formula) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : p≠3) (q3 : q≠3)
    {r s : ℤ} (root : RootAt (p*q) r) (target : RootAt (p*q) s)
    (output : (value P (p*q) r : ZMod (p*q)) = (s:ZMod (p*q)) * (value Q (p*q) r : ZMod (p*q)))
    (unit : IsUnit (value Q (p*q) r : ZMod (p*q)))
    (opposite : Agrees p r s ↔ ¬Agrees q r s) :
    0 < obstruction P Q ∧ (p*q:ℤ) ∣ obstruction P Q := by
  rw [reduce P root,reduce Q root] at output
  rw [reduce Q root] at unit
  have rep : Represents (p*q) (pair P) (pair Q) r s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Int.cast_sub,Int.cast_mul,output,sub_self]
  exact product_support hp hq p3 q3 root target rep ((unit_abs _ _).mp unit) opposite

end PrimeFactors.CubicProductFormula
