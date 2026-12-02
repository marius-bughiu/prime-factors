import Mathlib.Analysis.Fourier.ZMod

/-! # The real sine wave of the standard additive character -/

namespace PrimeFactors.OddPrefixSineWave
open scoped ComplexConjugate

/-- Imaginary part of the standard character on the complete residue grid. -/
noncomputable def sine {l : ℕ} [NeZero l] (x : ZMod l) : ℝ := (ZMod.stdAddChar x).im

/-- The signed product corresponding to four supplied residue columns. -/
noncomputable def signal {l : ℕ} [NeZero l] (a b c e t : ZMod l) : ℝ :=
  sine (t*a)*sine (t*b)*sine (t*c)*sine (t*e)

theorem conjugate {l : ℕ} [NeZero l] (x : ZMod l) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,←Circle.coe_inv_eq_conj,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]

theorem difference {l : ℕ} [NeZero l] (x : ZMod l) :
    ZMod.stdAddChar x-ZMod.stdAddChar (-x) = 2*Complex.I*(sine x : ℂ) := by
  rw [←conjugate]
  apply Complex.ext <;> simp [sine,Complex.mul_re,Complex.mul_im]; ring

/-- Away from zero, the character at an odd modulus lies outside the real axis. -/
theorem sine_ne_zero {l : ℕ} [NeZero l] (lo : Odd l) {x : ZMod l} (hx : x≠0) : sine x≠0 := by
  intro z
  have h:=difference x
  rw [z,Complex.ofReal_zero,mul_zero,sub_eq_zero,ZMod.injective_stdAddChar.eq_iff] at h
  have unit : IsUnit (2 : ZMod l) := (ZMod.isUnit_iff_coprime 2 l).mpr lo.coprime_two_left
  apply hx
  apply unit.mul_left_cancel
  rw [mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp h

theorem sine_le_one {l : ℕ} [NeZero l] (x : ZMod l) : |sine x|≤1 := by
  exact (Complex.abs_im_le_norm _).trans_eq (by simp [ZMod.stdAddChar_apply])

theorem signal_le_one {l : ℕ} [NeZero l] (a b c e t : ZMod l) : |signal a b c e t|≤1 := by
  simp only [signal,abs_mul]
  calc
    _ ≤ 1*1*1*1 := mul_le_mul (mul_le_mul (mul_le_mul (sine_le_one _) (sine_le_one _) (abs_nonneg _) zero_le_one)
      (sine_le_one _) (abs_nonneg _) (by norm_num)) (sine_le_one _) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

end PrimeFactors.OddPrefixSineWave
