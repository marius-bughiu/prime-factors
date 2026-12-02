import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! A logarithmic moment inequality for real signals bounded in magnitude by
sixteen. The nonzero geometric mean, the second moment and the signed mean
give a lower bound on the number of negative observations. -/

namespace PrimeFactors.OddGridLogMomentInequality

open Finset

theorem log_quadratic {x : ℝ} (pos : 0 < x) (bound : x ≤ 16) :
    19 * Real.log x ≤ 21*x - 20 - x^2 := by
  by_cases small : x ≤ 9
  · let y := Real.sqrt x
    have square : y^2 = x := Real.sq_sqrt pos.le
    have nonneg : 0 ≤ y := Real.sqrt_nonneg _
    have upper : y ≤ 3 := by nlinarith
    have logarithm := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pos)
    rw [Real.log_sqrt pos.le] at logarithm
    change Real.log x / 2 ≤ y - 1 at logarithm
    have factor : 0 ≤ (y-1)^2 * (19-(y+1)^2) := by
      apply mul_nonneg (sq_nonneg _)
      nlinarith only [mul_nonneg (show 0 ≤ 3-y by linarith) (show 0 ≤ 5+y by linarith)]
    rw [←square] at logarithm ⊢
    nlinarith only [logarithm, factor]
  · have logarithm := Real.log_le_log pos bound
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow] at logarithm
    norm_num only [Nat.cast_ofNat] at logarithm
    have interval := mul_nonneg (show 0 ≤ x-9 by linarith) (show 0 ≤ 16-x by linarith)
    nlinarith only [interval, bound, logarithm, Real.log_two_lt_d9]

/-- Every value is nonzero on the measured finite set. A geometric mean
at least one yields a lower bound for its sum of absolute values. -/
theorem absolute_moment {α : Type*} (s : Finset α) (F : α → ℝ)
    (nz : ∀ t ∈ s, F t ≠ 0) (bound : ∀ t ∈ s, |F t| ≤ 16)
    (mass : 0 ≤ ∑ t ∈ s, Real.log |F t|) :
    20*(s.card:ℝ) + ∑ t ∈ s, (F t)^2 ≤ 21*∑ t ∈ s, |F t| := by
  have h := sum_le_sum (s:=s) (fun t ht => log_quadratic (abs_pos.mpr (nz t ht)) (bound t ht))
  simp only [sq_abs, sum_sub_distrib, ←mul_sum, sum_const, nsmul_eq_mul] at h
  linarith

/-- A nonpositive signed sum bounds total absolute mass by twice the
maximum magnitude times the number of negative values. -/
theorem negative_mass {α : Type*} (s : Finset α) (F : α → ℝ) (M : ℝ)
    (bound : ∀ t ∈ s, |F t| ≤ M) (mean : ∑ t ∈ s, F t ≤ 0) :
    ∑ t ∈ s, |F t| ≤ 2*M*((s.filter fun t => F t < 0).card:ℝ) := by
  classical
  have point (t : α) (ht : t ∈ s) :
      |F t| ≤ 2*M*(if F t < 0 then (1:ℝ) else 0) + F t := by
    by_cases h : F t < 0
    · rw [if_pos h,abs_of_neg h,mul_one]
      linarith [(abs_le.mp (bound t ht)).1]
    · rw [if_neg h,abs_of_nonneg (le_of_not_gt h),mul_zero,zero_add]
  have total := sum_le_sum point
  simp only [sum_add_distrib, ←mul_sum, sum_boole] at total
  linarith

end PrimeFactors.OddGridLogMomentInequality
