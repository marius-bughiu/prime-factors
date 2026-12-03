import PrimeFactors.CubicHasseSeparation
import PrimeFactors.CubicHasseSextic

/-! Uniform translated readings on a mixed j=0 product; locating a
shift and computing its coefficient are distinct costs. -/
noncomputable section
namespace PrimeFactors.CubicHasseSexticCounts
open Polynomial CubicHasseCoefficient CubicHasseSeparation CubicHasseSextic
open scoped Polynomial
set_option exponentiation.threshold 8192
open private choose_unit from PrimeFactors.TranslatedHasse

theorem mixed {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (inert : p%6=5) (split : q%6=1)
    (band : p<2*q) {b : ℤ} (unit : (b:ZMod q)≠0) :
    p*q≤3*(hits (p*q) p (model b)).card ∧
      (p<q → 2*(p*q)≤3*(hits (p*q) p (model b)).card) := by
  let a:=p/6
  let h:=3*a+2
  let k:=q/2
  have P : p=6*a+5:=by dsimp only [a];omega
  have hp : p=2*h+1:=by dsimp only [h];omega
  have hq : q=2*k+1:=by dsimp only [k];omega
  have rem (l : ℕ) : reduction (model b) l=model (b:ZMod l):=by simp [reduction,model]
  apply counts hp hq (by omega) (by unfold model;compute_degree) _ _ _ band
  · rw [rem,coefficient,if_neg (by omega : ¬3∣2*h)]
  · rw [rem,coefficient,if_pos (by omega : 3∣2*k)]
    exact mul_ne_zero (pow_ne_zero _ unit) (choose_unit (by omega) (by omega))
  · rw [rem];exact cross_nonzero P (by omega) (by omega) unit

/-- At the mixed primes 11,19 a literal degree-five polynomial controls
every shift. -/
theorem cross_11_19 : shift (model (1:ZMod 19)) 5=X^2*(X^3+C 7) := by
  ext i
  have dl:=degree (by unfold model;compute_degree : (model (1:ZMod 19)).natDegree≤3) 5
  by_cases le : i≤5
  · rw [shift,hasseDeriv_coeff,coefficient, mul_add,←pow_add,coeff_add,coeff_X_pow,coeff_mul_C,coeff_X_pow]
    interval_cases i <;> decide +kernel
  · have dr : (X^2*(X^3+C 7):(ZMod 19)[X]).natDegree≤5:=by compute_degree
    rw [coeff_eq_zero_of_natDegree_lt (dl.trans_lt (by omega)),coeff_eq_zero_of_natDegree_lt (dr.trans_lt (by omega))]

/-- At the benchmark scale the positive integer summands in the literal
unit translation exceed 2^2044. -/
theorem full_length {u : ℕ} (size : 2^2047≤6*u+5) :
    2^2044 < (6*u+5-1)/2-(6*u+5-1+2)/3+1 := by
  rw [literal_length]
  have eq : 2^2047=8*2^2044:=by decide +kernel
  omega

end PrimeFactors.CubicHasseSexticCounts
