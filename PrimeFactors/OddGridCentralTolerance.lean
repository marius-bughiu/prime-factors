import PrimeFactors.OddGridNearHalf
import Mathlib.Data.Nat.Choose.Central

/-! # An elementary rate for the finite-grid central binomial tolerance -/

namespace PrimeFactors.OddGridCentralTolerance
open OddGridNearHalf OddGridHarmonics

private theorem square_bound (m : ℕ) :
    (3*(m:ℝ)+1)*(m.centralBinom:ℝ)^2≤((4:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    let C:ℝ:=m.centralBinom
    let D:ℝ:=(m+1).centralBinom
    have step : ((m:ℝ)+1)*D=2*(2*(m:ℝ)+1)*C := by
      dsimp [C,D]
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    push_cast
    rw [pow_succ]
    apply (mul_le_mul_iff_of_pos_right (show 0<((m:ℝ)+1)^2 by positivity)).mp
    calc
      _ = (3*(m+1)+1)*(((m:ℝ)+1)*D)^2 := by dsimp [D]; ring
      _ = (3*(m+1)+1)*(2*(2*(m:ℝ)+1)*C)^2 := by rw [step]
      _ ≤ 16*((m:ℝ)+1)^2*((3*(m:ℝ)+1)*C^2) := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg C)]
      _ ≤ 16*((m:ℝ)+1)^2*((4:ℝ)^m)^2 := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- The normalized central binomial coefficient is at most 1/√(3m+1).
The inductive polynomial estimate has slack exactly m before scaling. -/
theorem central_bound (m : ℕ) :
    (((2*m).choose m : ℕ):ℝ)/(4:ℝ)^m ≤ 1/Real.sqrt (3*(m:ℝ)+1) := by
  have b:=square_bound m
  rw [Nat.centralBinom_eq_two_mul_choose] at b
  have p : 0<3*(m:ℝ)+1 := by positivity
  have raw : Real.sqrt (3*(m:ℝ)+1)*((2*m).choose m:ℕ) ≤ (4:ℝ)^m := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt p.le]
    exact b
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr p)]
  linarith

/-- A closed-form, shrinking distance tolerance for every smoothing depth. -/
theorem relative {l : ℕ} [Fact l.Prime] (lo : Odd l) (n : ℕ) (a b c e : (ZMod l)ˣ)
    (large : 2*2^n<l) (free : NoRelation (3^n) a.val b.val c.val e.val) :
    |(distance a b c e : ℝ)/(l/2 : ℕ)-1/2| ≤ 2/Real.sqrt (3*(2:ℝ)^n+1) := by
  have h:=mul_le_mul_of_nonneg_left (central_bound (2^n)) (by norm_num : (0:ℝ)≤2)
  have bound:=OddGridNearHalf.relative lo n a b c e large free
  exact bound.trans (by simpa only [←mul_div_assoc,mul_one,Nat.cast_pow,Nat.cast_ofNat] using h)

end PrimeFactors.OddGridCentralTolerance
