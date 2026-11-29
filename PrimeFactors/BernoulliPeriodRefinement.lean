import PrimeFactors.PeriodicEulerDerivative

/-! # Independence of the chosen period of a Bernoulli moment

Repeating the same coefficient sequence multiplies its generating polynomial
by a geometric sum. The same factor occurs in exp(rd t) - 1.
-/

namespace PrimeFactors.BernoulliPeriodRefinement

open Finset PeriodicEulerDerivative
open scoped Polynomial PowerSeries
open private bernSum bern_jet bern_sum_generating exp_pow_ne_one series_X
  from PrimeFactors.PeriodicEulerDerivative

noncomputable section

/-- The coefficient polynomial for r copies of the original d positions. -/
theorem repeated_numerator {d : ℕ} {χ : ℕ → ℤ} (period : Function.Periodic χ d) (r : ℕ) :
    numerator (r*d) χ = numerator d χ*∑ i∈range r,(Polynomial.X^d)^i := by
  induction r with
  | zero => simp [numerator]
  | succ r ih =>
    rw [Nat.succ_mul,numerator,sum_range_add]
    change numerator (r*d) χ + _ = _
    rw [ih,sum_range_succ,mul_add]
    congr 1
    unfold numerator
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    have same : χ (r*d+a)=χ a := by simpa [Nat.add_comm] using period.nat_mul r a
    rw [same,show r*d+a=a+d*r by ring,pow_add,pow_mul]
    ring

private theorem series_scale {d r : ℕ} (dp : 0<d) (rp : 0<r) {χ : ℕ → ℤ}
    (period : Function.Periodic χ d) :
    bernSum (r*d) χ = PowerSeries.C ℚ (r:ℚ)*bernSum d χ := by
  let E := PowerSeries.exp ℚ
  let G := ∑ i∈range r,(E^d)^i
  have geom : (E^(r*d)-1) = (E^d-1)*G := by
    dsimp [G]; rw [mul_geom_sum,←pow_mul,Nat.mul_comm d r]
  have poly : series (numerator (r*d) χ) = series (numerator d χ)*G := by
    rw [repeated_numerator period r,map_mul,map_sum]
    simp only [map_pow,series_X,G,E]
  have big := Nat.mul_pos rp dp
  apply mul_right_cancel₀ (sub_ne_zero.mpr (exp_pow_ne_one big))
  rw [bern_sum_generating big,poly]
  change _ = PowerSeries.C ℚ (r:ℚ)*bernSum d χ*(E^(r*d)-1)
  rw [geom,show PowerSeries.C ℚ (r:ℚ)*bernSum d χ*((E^d-1)*G) =
    PowerSeries.C ℚ (r:ℚ)*(bernSum d χ*(E^d-1))*G by ring]
  dsimp only [E]
  rw [bern_sum_generating dp,Nat.cast_mul,map_mul]
  ring

private theorem bern_sum_jet (D : ℕ) (χ : ℕ → ℤ) (m : ℕ) :
    jet (m+1) (bernSum D χ) = (D:ℚ)*bernoulliValue D χ m := by
  simp only [bernSum,jet_sum,jet_const_mul,bern_jet,bernoulliValue,←mul_assoc,
    mul_comm (D:ℚ) ((D:ℚ)^m),←pow_succ,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

/-- The normalized generalized Bernoulli coefficient is unchanged under
any positive integral repetition, for every integer coefficient sequence
with the given period. -/
theorem refine {d r : ℕ} (dp : 0<d) (rp : 0<r) {χ : ℕ → ℤ}
    (period : Function.Periodic χ d) (m : ℕ) :
    bernoulliValue (r*d) χ m = bernoulliValue d χ m := by
  have h := congrArg (jet (m+1)) (series_scale dp rp period)
  rw [bern_sum_jet,jet_const_mul,bern_sum_jet,Nat.cast_mul,←mul_assoc] at h
  exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast rp.ne') (by exact_mod_cast dp.ne')) h

/-- Independence of the particular finite period for the value normalized
as at a nonpositive integer of a Dirichlet L-function. -/
theorem normalized_refine {d r : ℕ} (dp : 0<d) (rp : 0<r) {χ : ℕ → ℤ}
    (period : Function.Periodic χ d) (m : ℕ) :
    -bernoulliValue (r*d) χ m/(m+1) = -bernoulliValue d χ m/(m+1) := by
  rw [refine dp rp period]

end

end PrimeFactors.BernoulliPeriodRefinement
