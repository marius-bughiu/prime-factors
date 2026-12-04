import PrimeFactors.PascalSubsetDenominator
import PrimeFactors.SchoenfeldLcmWindow
import PrimeFactors.Certificate

/-! The exact logarithm of the universal denominator and the envelope from
Schoenfeld's external Chebyshev estimate, evaluated at real quotients. -/
namespace PrimeFactors.PascalDenominatorChebyshev

open Finset ChebyshevPrimePowers PascalSubsetDenominator LcmConvergentObstruction
open SchoenfeldLcmWindow

private theorem prefix_spec {v n : ℕ} : prefixLCM v ∣ n ↔ ∀ j ∈ Icc 1 v, j ∣ n := by
  induction v with
  | zero => simp [prefixLCM]
  | succ v ih =>
    rw [prefixLCM, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨small, last⟩ j hj
      obtain ⟨lo, hi⟩ := mem_Icc.mp hj
      by_cases endpt : j = v+1
      · simpa only [endpt] using last
      · exact small j (mem_Icc.mpr ⟨lo, by omega⟩)
    · intro h
      exact ⟨fun j hj => h j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
        (mem_Icc.mp hj).2.trans (Nat.le_succ v)⟩), h _ (by simp)⟩

private theorem L_spec {v n : ℕ} : L v ∣ n ↔ ∀ j ∈ Icc 1 v, j ∣ n := by
  have one : D v 1 = L v := by simp [D]
  rw [← one, ← least]
  constructor
  · intro h j hj
    simpa using h {j} (singleton_subset_iff.mpr hj) (by simp)
  · intro h S sub small
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    · obtain ⟨j, rfl⟩ := card_eq_one.mp (le_antisymm small (card_pos.mpr ne))
      simpa using h j (sub (mem_singleton_self j))

/-- The prime-power product and the recursive LCM in the two local libraries
agree at every index, including zero. -/
theorem L_eq_prefix (v : ℕ) : L v = prefixLCM v :=
  Nat.dvd_antisymm (L_spec.mpr (prefix_spec.mp dvd_rfl)) (prefix_spec.mpr (L_spec.mp dvd_rfl))

/-- Integral cutoffs in the LCM match the real argument of ψ exactly. -/
theorem log_lcm_div (v j : ℕ) : Real.log (L (v/j)) = psi ((v:ℝ)/j) := by
  rw [L_eq_prefix, ← psi_eq_log_prefix]
  simp [psi, Nat.floor_div_eq_div]

/-- No analytic hypothesis or floor-error correction is needed for the identity. -/
theorem log_denominator (v r : ℕ) :
    Real.log (D v r) = ∑ i ∈ range r, psi ((v:ℝ)/(i+1:ℕ)) := by
  induction r with
  | zero => simp [D]
  | succ r ih =>
    rw [succ, Nat.cast_mul, Real.log_mul (by exact_mod_cast (positive v r).ne')
      (by exact_mod_cast (L_pos _).ne'), ih, sum_range_succ, log_lcm_div]

noncomputable def H (r : ℕ) : ℝ := ∑ i ∈ range r, ((i+1:ℕ):ℝ)⁻¹

noncomputable def errorAt (x : ℝ) : ℝ := Real.sqrt x * Real.log x ^ 2 / (8*Real.pi)

noncomputable def totalError (v r : ℕ) : ℝ := ∑ i ∈ range r, errorAt ((v:ℝ)/(i+1:ℕ))

/-- Each positive endpoint must be in the upstream theorem's domain.
The only analytic input is the explicitly supplied `Schoenfeld` proposition. -/
theorem envelope (bound : Schoenfeld) {v r : ℕ} (rank : 0 < r)
    (endpoints : 73.2 * (r:ℝ) ≤ v) :
    |Real.log (D v r) - v*H r| < totalError v r := by
  rw [log_denominator, H, mul_sum, ← sum_sub_distrib]
  simp_rw [← div_eq_mul_inv]
  refine (abs_sum_le_sum_abs _ _).trans_lt (sum_lt_sum_of_nonempty
    (nonempty_range_iff.mpr rank.ne') ?_)
  intro i hi
  have k : i+1 ≤ r := mem_range.mp hi
  have pos : (0:ℝ) < (i+1:ℕ) := by positivity
  have scale : 73.2*(i+1:ℕ) ≤ 73.2*(r:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k) (by norm_num)
  exact bound _ ((le_div_iff₀ pos).mpr (scale.trans endpoints))

/-- The denominator increases weakly with the prefix index. -/
theorem monotone (r : ℕ) : Monotone (fun v => D v r) := by
  intro a b h
  unfold D
  exact Finset.prod_le_prod' fun i _ => L_mono (Nat.div_le_div_right h)

/-- A positive public multiplier translates the band by exactly its logarithm. -/
theorem weighted_envelope (bound : Schoenfeld) {v r m : ℕ} (rank : 0 < r) (hm : 0 < m)
    (start : 73.2*(r:ℝ) ≤ v) :
    |Real.log (m*D v r : ℕ) - (Real.log m + v*H r)| < totalError v r := by
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast (positive ..).ne'),
    add_sub_add_left_eq_sub]
  exact envelope bound rank start

/-- Use multiplier 1 for the bare denominator and v+2 for the canonical digit
height. Strict endpoint comparisons bracket the last prefix below the ceiling. -/
theorem window (bound : Schoenfeld) (weight : ℕ → ℕ) (pw : ∀ j, 0 < weight j)
    (mw : Monotone weight) {v w r n : ℕ} (rank : 0 < r) (cap : 0 < n)
    (start : 73.2*(r:ℝ) ≤ v) (stop : 73.2*(r:ℝ) ≤ w)
    (left : Real.log (weight v) + v*H r+totalError v r ≤ Real.log n)
    (right : Real.log n ≤ Real.log (weight w) + w*H r-totalError w r) :
    ∃ J : ℕ, v ≤ J ∧ J < w ∧ ∀ j, weight j*D j r < n ↔ j ≤ J := by
  let cost := fun j => weight j * D j r
  have pos (j) : 0 < cost j := Nat.mul_pos (pw j) (positive ..)
  have mono : Monotone cost := fun _ _ h => Nat.mul_le_mul (mw h) (monotone r h)
  have lo := (abs_lt.mp (weighted_envelope bound rank (pw v) start)).2
  have hi := (abs_lt.mp (weighted_envelope bound rank (pw w) stop)).1
  have fits : cost v < n := by
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr (pos v))
      (Nat.cast_pos.mpr cap)).mp (by linarith : Real.log (weight v*D v r : ℕ) < Real.log n)
  have exceeds : n < cost w := by
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr cap)
      (Nat.cast_pos.mpr (pos w))).mp (by linarith : Real.log n < Real.log (weight w*D w r : ℕ))
  have below (j : ℕ) (hj : cost j < n) : j < w :=
    lt_of_not_ge fun past => (exceeds.trans_le (mono past)).asymm hj
  let J := Nat.findGreatest (fun j => cost j < n) w
  have fitsJ : cost J < n := Nat.findGreatest_spec (P := fun j => cost j < n) (below v fits).le fits
  exact ⟨J, Nat.le_findGreatest (below v fits).le fits, below J fitsJ, fun j =>
    ⟨fun hj => Nat.le_findGreatest (below j hj).le hj, fun hj => (mono hj).trans_lt fitsJ⟩⟩

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
/-- Exact unconditional rank-two boundaries for every 1024-bit threshold, first
for the denominator alone and then for the canonical digit height. -/
theorem exact_1024 :
    D 466 2 < 2^1023 ∧ 2^1024 < D 467 2 ∧
    (465+2)*D 465 2 < 2^1023 ∧ 2^1024 < (466+2)*D 466 2 := by
  simp only [pairs, L_eq_prefix]
  decide +kernel

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
/-- Exact rank-two boundaries for 2048-bit public ceilings. -/
theorem exact_2048 :
    D 946 2 < 2^2047 ∧ 2^2048 < D 947 2 ∧
    (940+2)*D 940 2 < 2^2047 ∧ 2^2048 < (941+2)*D 941 2 := by
  simp only [pairs, L_eq_prefix]
  decide +kernel

open private radius_le dyadic_log from PrimeFactors.SchoenfeldLcmWindow

private theorem pair_error (v : ℕ) :
    totalError v 2 = errorAt v + errorAt ((v:ℝ)/2) := by
  norm_num [totalError, sum_range_succ]

/-- Schoenfeld alone brackets the canonical height cutoff for any 1024-bit
ceiling in [436,505]. The exact elementary computation above gives 465. -/
theorem canonical_1024 (bound : Schoenfeld) {p : ℕ} (lo : 2^1023 ≤ p) (hi : p < 2^1024) :
    ∃ J : ℕ, 436 ≤ J ∧ J < 506 ∧ ∀ j, (j+2)*D j 2 < p ↔ j ≤ J := by
  have pos : 0 < p := (pow_pos (by decide : 0 < (2:ℕ)) 1023).trans_le lo
  have h2 : H 2 = (3:ℝ)/2 := by norm_num [H, sum_range_succ]
  apply window bound (fun j => j+2) (fun j => Nat.succ_pos (j+1)) (fun _ _ h => Nat.add_le_add_right h 2)
    (by decide : 0 < 2) pos (by norm_num) (by norm_num)
  · have cap := Real.log_le_log (by positivity : 0 < (2:ℝ)^1023)
      (by exact_mod_cast lo : (2:ℝ)^1023 ≤ p)
    rw [Real.log_pow] at cap
    have l (x : ℕ) (h : x^5 ≤ 2^44) (xp : 0<x) : Real.log x ≤ 6.10 := by
      have h' := dyadic_log (x:=(x:ℝ)) (k:=5) (t:=44) (Nat.cast_pos.mpr xp) (by exact_mod_cast h)
      norm_num only [Nat.cast_ofNat] at h'
      linarith [Real.log_two_lt_d9]
    have s := dyadic_log (x:=218) (k:=5) (t:=39) (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at s
    have r₁ := radius_le (x:=436) (s:=20.9) (l:=6.10) (by norm_num) (l _ (by decide) (by decide))
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    have r₂ := radius_le (x:=218) (s:=14.8) (l:=5.41) (by norm_num) (by linarith [Real.log_two_lt_d9])
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    rw [pair_error, h2]
    norm_num [errorAt] at cap ⊢
    linarith [l 438 (by decide) (by decide), Real.log_two_gt_d9]
  · have cap := Real.log_le_log (Nat.cast_pos.mpr pos)
      (by exact_mod_cast hi.le : (p:ℝ) ≤ 2^1024)
    rw [Real.log_pow] at cap
    have p₁ := dyadic_log (x:=506) (k:=1) (t:=9) (by norm_num) (by norm_num)
    have p₂ := dyadic_log (x:=253) (k:=1) (t:=8) (by norm_num) (by norm_num)
    have wt := Real.log_le_log (by positivity : 0 < (2:ℝ)^8) (by norm_num : (2:ℝ)^8 ≤ 508)
    rw [Real.log_pow] at wt
    norm_num only [Nat.cast_ofNat, one_mul] at p₁ p₂ wt cap
    have r₁ := radius_le (x:=506) (s:=22.5) (l:=6.24) (by norm_num) (by linarith [Real.log_two_lt_d9])
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    have r₂ := radius_le (x:=253) (s:=15.91) (l:=5.55) (by norm_num) (by linarith [Real.log_two_lt_d9])
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    rw [pair_error, h2]
    norm_num [errorAt]
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

/-- On this selected small product the bare denominator fits through ten,
while the sufficient three-digit height fits only through eight. -/
theorem control :
    ExactFactorization 40002400027 [200003, 200009] ∧ D 10 2 < 200003 ∧
    200003 < D 11 2 ∧ (8+2)*D 8 2 < 200003 ∧ 200003 < (9+2)*D 9 2 := by
  constructor
  · norm_num [ExactFactorization]
  · simp only [pairs, L_eq_prefix]
    decide +kernel

end PrimeFactors.PascalDenominatorChebyshev
