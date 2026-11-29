import PrimeFactors.CoupledDivisorBin
import Mathlib.Algebra.Order.Chebyshev

/-!
# Average size of the two-bin kernel at 323

The exact mean square of the combined Fourier multiplier is 193. Consequently
complex disk errors in the samples, or errors in their local unit projections,
can be averaged with amplification at most √193 / 84 in the reconstructed
factor sum. The bound concerns the precision of the supplied readings.
-/

namespace PrimeFactors.CoupledProjectionPrecision
open Finset CoupledDivisorBin DivisorAliasInterval
open scoped ComplexConjugate

noncomputable def kernel (ω : ℂ) (j : ℕ) : ℂ :=
  (ω ^ j) ^ 28 * (12 - 7 * (ω ^ j) ^ 74)

private theorem projection_eq (ω : ℂ) (j : ℕ) (z : ℂ) :
    19 * projection ω j z = (kernel ω j * z).re := by
  have k : kernel ω j * z = 12 * ((ω ^ j) ^ 28 * z) - 7 * ((ω ^ j) ^ 102 * z) := by
    rw [kernel, show (102 : ℕ) = 28 + 74 by decide, pow_add]
    ring
  rw [k, projection, Complex.sub_re]
  norm_num [Complex.mul_re]
  ring

/-- The two real endpoints use only the real component of their samples. -/
theorem endpoint {ω : ℂ} (root : IsPrimitiveRoot ω 120) {j : ℕ} (hj : j = 0 ∨ j = 60)
    (z : ℂ) : 19 * projection ω j z = 5 * z.re := by
  have k : kernel ω j = 5 := by
    rcases hj with rfl | rfl
    · norm_num [kernel]
    · have a : (ω ^ 60) ^ 28 = (ω ^ 120) ^ 14 := by rw [←pow_mul, ←pow_mul]
      have b : (ω ^ 60) ^ 74 = (ω ^ 120) ^ 37 := by rw [←pow_mul, ←pow_mul]
      norm_num [kernel, a, b, root.pow_eq_one]
  rw [projection_eq, k]
  norm_num [Complex.mul_re]

/-- Every local direction is defined since the modulus of the kernel is at least five. -/
theorem kernel_lower {ω : ℂ} (unit : ‖ω‖ = 1) (j : ℕ) : 5 ≤ ‖kernel ω j‖ := by
  have bound := norm_sub_norm_le (12 : ℂ) (7 * (ω ^ j) ^ 74)
  rw [kernel, norm_mul]
  simp [norm_mul, norm_pow, unit] at bound ⊢
  linarith only [bound]

private theorem squareKernel {ω : ℂ} (unit : ‖ω‖ = 1) (j : ℕ) :
    ‖kernel ω j‖ ^ 2 = 193 - 168 * ((ω ^ j) ^ 74).re := by
  let z := (ω ^ j) ^ 74
  have zn : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq, z, norm_pow, unit]
  rw [kernel, norm_mul]
  simp only [norm_pow, unit, one_pow, one_mul]
  change ‖12 - 7 * z‖ ^ 2 = 193 - 168 * z.re
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  norm_num [map_mul, Complex.mul_re, zn]
  ring

theorem sum_square {ω : ℂ} (root : IsPrimitiveRoot ω 120) :
    ∑ j ∈ range 120, ‖kernel ω j‖ ^ 2 = 120 * 193 := by
  have orth := CircularCoefficientFilter.finite_filter root ({0} : Finset ℕ) (fun _ => 1) 1 74
  have zeroC : ∑ j ∈ range 120, (ω ^ j) ^ 74 = 0 := by
    simpa [Finset.filter_singleton, show ¬ (120 ∣ (74 : ℕ)) by decide] using orth
  have zeroR := congrArg Complex.re zeroC
  simp only [Complex.re_sum, Complex.zero_re] at zeroR
  simp_rw [squareKernel (root.norm'_eq_one (by decide))]
  rw [sum_sub_distrib, ←mul_sum, zeroR]
  simp

theorem mean_norm {ω : ℂ} (root : IsPrimitiveRoot ω 120) :
    (∑ j ∈ range 120, ‖kernel ω j‖) / 120 ≤ Real.sqrt 193 := by
  have cs := sq_sum_le_card_mul_sum_sq (s := range 120) (f := fun j => ‖kernel ω j‖)
  rw [sum_square root, card_range] at cs
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  norm_num at cs
  linarith only [cs]

private def representative (j : ℕ) := min j (120-j)

private theorem norm_representative {ω : ℂ} (root : IsPrimitiveRoot ω 120) {j : ℕ}
    (mem : j ∈ range 120) : ‖kernel ω (representative j)‖ = ‖kernel ω j‖ := by
  by_cases low : j ≤ 120-j
  · simp [representative, min_eq_left low]
  rw [representative, min_eq_right (by omega)]
  have lo : j ≤ 120 := (mem_range.mp mem).le
  have unit := root.norm'_eq_one (by decide : (120 : ℕ) ≠ 0)
  have nz : ω ≠ 0 := by intro k; simp [k] at unit
  have mirror : ω ^ (120-j) = conj (ω ^ j) := by
    apply (mul_left_inj' (pow_ne_zero j nz)).mp
    rw [←pow_add, Nat.sub_add_cancel lo, root.pow_eq_one,
      ←Complex.inv_eq_conj (by simp [norm_pow, unit]), inv_mul_cancel₀ (pow_ne_zero j nz)]
  rw [kernel, mirror, kernel]
  have h : conj ((ω ^ j) ^ 28 * (12 - 7 * (ω ^ j) ^ 74)) =
      (conj (ω ^ j)) ^ 28 * (12 - 7 * (conj (ω ^ j)) ^ 74) := by
    simp only [map_mul, map_pow, map_sub, map_ofNat]
  rw [←h, Complex.norm_conj]

private theorem weighted {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Y : ℕ → ℝ) {ε : ℝ}
    (nonneg : 0 ≤ ε)
    (read : ∀ j ∈ range 61, |19 * Y j - (kernel ω j * polynomialValue 323 (ω^j)).re|
      ≤ ε * ‖kernel ω j‖) :
    |estimate Y - (coeff 323 : ℝ)| ≤ ε * Real.sqrt 193 / 84 := by
  let T (j : ℕ) := projection ω j (polynomialValue 323 (ω^j))
  have exactMean : estimate T = (coeff 323 : ℝ) := by
    have eq := projected root T (ε := 0) (by simp [T])
    exact sub_eq_zero.mp (by simpa using eq)
  have atRep (j : ℕ) (hj : j ∈ range 120) :
      |19 * (Y (representative j) - T (representative j))| ≤ ε * ‖kernel ω j‖ := by
    have rep : representative j ∈ range 61 := by
      rw [mem_range, representative]
      omega
    dsimp only [T]
    rw [mul_sub, projection_eq, ←norm_representative root hj]
    exact read _ rep
  have triangle := abs_sum_le_sum_abs
    (fun j => 19 * (Y (representative j) - T (representative j))) (range 120)
  have bd := triangle.trans (sum_le_sum atRep)
  simp only [←mul_sum] at bd
  have cost := mul_le_mul_of_nonneg_left (mean_norm root) nonneg
  have diff : estimate Y - estimate T =
      (∑ j ∈ range 120, 19 * (Y (representative j) - T (representative j))) / (120 * 84) := by
    rw [←mul_sum, sum_sub_distrib]
    unfold estimate representative
    ring
  rw [←exactMean, diff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120 * 84)]
  rw [←mul_sum]
  linarith only [bd, cost]

/-- Disk errors in each raw complex sample propagate through its own multiplier. -/
theorem raw_bound {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Z : ℕ → ℂ) {ε : ℝ}
    (nonneg : 0 ≤ ε) (read : ∀ j ∈ range 61, ‖Z j - polynomialValue 323 (ω ^ j)‖ ≤ ε) :
    |estimate (fun j => projection ω j (Z j)) - (coeff 323 : ℝ)| ≤ ε * Real.sqrt 193 / 84 := by
  apply weighted root _ nonneg
  intro j hj
  rw [projection_eq, ←Complex.sub_re, ←mul_sub]
  calc
    _ ≤ ‖kernel ω j * (Z j - polynomialValue 323 (ω ^ j))‖ := Complex.abs_re_le_norm _
    _ = ‖Z j - polynomialValue 323 (ω ^ j)‖ * ‖kernel ω j‖ := by rw [norm_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (read j hj) (norm_nonneg _)

/-- Real part in the local direction selected by the combined kernel. -/
noncomputable def unitReading (ω : ℂ) (j : ℕ) (z : ℂ) : ℝ :=
  (kernel ω j * z).re / ‖kernel ω j‖

/-- Convert a local unit projection to the normalization used by the two-bin estimator. -/
noncomputable def reweight (ω : ℂ) (Y : ℕ → ℝ) (j : ℕ) : ℝ := ‖kernel ω j‖ * Y j / 19

private theorem scale_reading (ω : ℂ) (j : ℕ) (z : ℂ) :
    ‖kernel ω j‖ * unitReading ω j z = (kernel ω j * z).re := by
  by_cases zero : kernel ω j = 0
  · simp [unitReading, zero]
  · unfold unitReading
    field_simp [norm_ne_zero_iff.mpr zero]

theorem unit_bound {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Y : ℕ → ℝ) {ε : ℝ}
    (nonneg : 0 ≤ ε)
    (read : ∀ j ∈ range 61, |Y j - unitReading ω j (polynomialValue 323 (ω ^ j))| ≤ ε) :
    |estimate (reweight ω Y) - (coeff 323 : ℝ)| ≤ ε * Real.sqrt 193 / 84 := by
  apply weighted root _ nonneg
  intro j hj
  rw [reweight, show 19 * (‖kernel ω j‖ * Y j / 19) = ‖kernel ω j‖ * Y j by ring,
    ←scale_reading, ←mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (read j hj) (norm_nonneg _)

private theorem recover_six (Y : ℕ → ℝ)
    (error : |estimate Y - (coeff 323 : ℝ)| ≤ 6 * Real.sqrt 193 / 84) :
    recoverFromSigma 323 (decodedSigma Y) = (17, 19) := by
  have strict : Real.sqrt 193 < 14 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have sum : coeff 323 = 36 :=
    coeff_semiprime (p := 17) (q := 19) (by decide) (by decide) (by decide)
  rw [sum] at error
  have close := abs_le.mp error
  have rounded : ⌊(estimate Y + 1) / 2⌋₊ = 18 := by
    apply (Nat.floor_eq_iff' (by decide : (18 : ℕ) ≠ 0)).mpr
    norm_num at close ⊢
    constructor <;> linarith only [close.1, close.2, strict]
  rw [decodedSigma, rounded]
  decide +kernel

theorem recover_raw {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Z : ℕ → ℂ)
    (read : ∀ j ∈ range 61, ‖Z j - polynomialValue 323 (ω ^ j)‖ ≤ 6) :
    recoverFromSigma 323 (decodedSigma (fun j => projection ω j (Z j))) = (17, 19) :=
  recover_six _ (raw_bound root Z (by norm_num) read)

theorem recover_unit {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Y : ℕ → ℝ)
    (read : ∀ j ∈ range 61, |Y j - unitReading ω j (polynomialValue 323 (ω ^ j))| ≤ 6) :
    recoverFromSigma 323 (decodedSigma (reweight ω Y)) = (17, 19) :=
  recover_six _ (unit_bound root Y (by norm_num) read)

end PrimeFactors.CoupledProjectionPrecision
