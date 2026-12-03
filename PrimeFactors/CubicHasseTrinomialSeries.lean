import PrimeFactors.CubicHasseTrinomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The inverse square root generating the specialization, checked formally
in characteristic zero. -/
noncomputable section
namespace PrimeFactors.CubicHasseTrinomialSeries
open CubicHasseTrinomial PowerSeries
open scoped PowerSeries

def series : ℚ⟦X⟧ := mk (T ℚ)
def discriminant : ℚ⟦X⟧ := 1-C ℚ 6*X-C ℚ 3*X^2

private theorem equation : discriminant*d⁄dX ℚ series=(C ℚ 3+C ℚ 3*X)*series := by
  ext n
  simp only [discriminant,sub_mul,add_mul,one_mul,pow_two X,mul_assoc,map_sub,map_add,coeff_C_mul]
  cases n with
  | zero=>simp [series,coeff_derivative,coeff_zero_X_mul,initial.1,initial.2]
  | succ n=>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,coeff_derivative,coeff_derivative]
    cases n with
    | zero=>simp [series,coeff_zero_X_mul,initial.1,initial.2];have s:=step (R:=ℚ) 0;norm_num [initial.1,initial.2] at s;linear_combination s
    | succ k=>
      simp only [coeff_succ_X_mul,coeff_derivative,series,coeff_mk,Nat.cast_succ]
      have s:=step (R:=ℚ) (k+1);push_cast at s;linear_combination s

theorem inverse_sqrt : discriminant*series^2=1 := by
  apply PowerSeries.derivative.ext
  · have D : d⁄dX ℚ discriminant= -(2*(C ℚ 3+C ℚ 3*X)):=by
      simp [discriminant,pow_two,Derivation.leibniz,smul_eq_mul,show (6:ℚ)=3+3 by norm_num];ring
    rw [Derivation.leibniz,D,pow_two,Derivation.leibniz,Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]
    linear_combination 2*series*equation
  · simp [discriminant,series,initial.1]

end PrimeFactors.CubicHasseTrinomialSeries
