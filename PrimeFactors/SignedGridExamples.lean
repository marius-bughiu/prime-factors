import PrimeFactors.SignedGridDivisorResponse
import PrimeFactors.DivisorAliasInterval
import Mathlib.Data.Nat.Dist

/-!
# Signed responses on the actual finite divisor polynomial

The four weights on 77 are chosen from the test offsets alone. In the second
control two free responses of an optimal eight-period filter are adjusted
*after* summing the actual off-target coefficients of 143. This separates
a bound on individual responses from a bound on their signed total.
-/
namespace PrimeFactors.SignedGridExamples
open Finset SignedGridDivisorResponse DivisorAliasInterval

/-- Entries are integer numerators indexed from period one. -/
def entry (w : List ℤ) (m : ℕ) : ℤ := w[m-1]?.getD 0

noncomputable def weights (w : List ℤ) (den : ℕ) (m : ℕ) : ℝ := entry w m / (den : ℝ)

noncomputable def raw (w : List ℤ) (j : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 w.length, if m ∣ j then entry w m else 0

theorem reading (w : List ℤ) (den j : ℕ) :
    response w.length (weights w den) j = (raw w j : ℝ) / den := by
  simp only [response, weights, raw, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_div]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp

theorem bin_iff {N v m : ℕ} : m ∣ Nat.dist v N ↔ Nat.ModEq m v N := by
  rcases le_total v N with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

/-- The degree v appears in period m exactly when m divides its distance from N. -/
noncomputable def term (N : ℕ) (w : List ℤ) (den v : ℕ) : ℝ :=
  (coeff v : ℝ) * response w.length (weights w den) (Nat.dist v N)

private noncomputable def numerator (N : ℕ) (w : List ℤ) (v : ℕ) : ℤ :=
  coeff v * raw w (Nat.dist v N)

private theorem term_eq (N : ℕ) (w : List ℤ) (den v : ℕ) :
    term N w den v = (numerator N w v : ℝ) / den := by
  rw [term, reading, numerator, Int.cast_mul, mul_div_assoc]

/-- The total deliberately excludes the target degree. -/
noncomputable def offTarget (N : ℕ) (w : List ℤ) (den : ℕ) : ℝ :=
  ∑ v ∈ (Icc 2 (4*N)).erase N, term N w den v

private theorem offTarget_eq (N : ℕ) (w : List ℤ) (den : ℕ) :
    offTarget N w den = ((∑ v ∈ (Icc 2 (4*N)).erase N, numerator N w v : ℤ) : ℝ) / den := by
  simp only [offTarget, term_eq, Int.cast_sum, sum_div]

open ArithmeticFunction
open scoped ArithmeticFunction

private def smallMu (k : ℕ) : ℤ :=
  ([0,1,-1,-1,0,-1,1,-1,0,0,1,-1,0,-1,1,1,0] : List ℤ)[k]?.getD 0

private theorem smallMu_eq {k : ℕ} (kp : 0 < k) (cap : k ≤ 16) : smallMu k = μ k := by
  let δ (n : ℕ) := if n = 1 then (1 : ℤ) else 0
  have closed (m n : ℕ) (dv : m∣n) (hn : n∈Set.Icc 1 16) : m∈Set.Icc 1 16 :=
    ⟨Nat.pos_of_dvd_of_pos dv hn.1, (Nat.le_of_dvd hn.1 dv).trans hn.2⟩
  have computed : ∀ n ∈ Icc 1 16, (∑ d ∈ n.divisors, smallMu d) = δ n := by decide +kernel
  have exactMu (n : ℕ) : (∑ d ∈ n.divisors, μ d) = δ n := by
    simpa only [coe_mul_zeta_apply, one_apply, δ] using
      congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  have inv := sum_eq_iff_sum_mul_moebius_eq_on (f := smallMu) (g := δ) (Set.Icc 1 16) closed
  exact (inv.mp (fun n _ h => computed n (mem_Icc.mpr h)) k kp ⟨kp,cap⟩).symm.trans
    ((sum_eq_iff_sum_mul_moebius_eq_on (f := (μ : ℕ → ℤ)) (g := δ) (Set.Icc 1 16) closed).mp (fun n _ _ => exactMu n) k kp ⟨kp,cap⟩)

private noncomputable def smallMass (B : ℕ) : ℤ :=
  ∑ j ∈ Icc 1 B, |∑ k ∈ Icc 1 (B/j), smallMu k|

private theorem smallMass_eq {B : ℕ} (cap : B ≤ 16) : mass B = (smallMass B : ℝ) := by
  simp only [mass, smallMass, Int.cast_sum, Int.cast_abs]
  apply sum_congr rfl
  intro j _
  unfold mertens
  simp only [Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [smallMu_eq (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans ((Nat.div_le_self ..).trans cap))]

/-- Exact denominators for the sharp bounds at the three tested lengths. -/
theorem response_masses : mass 4 = 3 ∧ mass 8 = 7 ∧ mass 16 = 15 := by
  have vals : smallMass 4 = 3 ∧ smallMass 8 = 7 ∧ smallMass 16 = 15 := by decide +kernel
  rw [smallMass_eq (by decide : 4≤16), smallMass_eq (by decide : 8≤16),
    smallMass_eq (le_refl 16), vals.1, vals.2.1, vals.2.2]
  norm_num

def four : List ℤ := [-1,1,2,1]

/-- For 1 ≤ j ≤ 4 the normalized responses are (-1,0,1,1)/3. -/
theorem four_responses : raw four 0 = 3 ∧
    [raw four 1, raw four 2, raw four 3, raw four 4] = [-1,0,1,1] := by decide +kernel

/-- On the four nearby multiples of seven, these are the actual signed
contributions, including the full proper-divisor coefficient of each degree. -/
theorem individual77 :
    term 77 four 3 84 = -139/3 ∧ term 77 four 3 91 = 0 ∧
    term 77 four 3 98 = 24 ∧ term 77 four 3 105 = 86/3 := by
  have vals : [numerator 77 four 84,numerator 77 four 91,
    numerator 77 four 98,numerator 77 four 105] = [-139,0,72,86] := by decide +kernel
  simp only [List.cons.injEq, and_true] at vals
  simp [term_eq, vals.1, vals.2.1, vals.2.2.1, vals.2.2.2]
  norm_num

/-- The signed total over every off-target degree in [2,308] is exactly -2500. -/
theorem total77 : offTarget 77 four 3 = -2500 := by
  have val : (∑ v ∈ (Icc 2 (4*77)).erase 77, numerator 77 four v) = -7500 := by decide +kernel
  rw [offTarget_eq, val]
  norm_num

/-- Retrospective example using all off-target coefficients. Divide by 973. -/
def calibrated : List ℤ := [-139,0,92,264,278,186,278,14]

/-- The filter gives the target weight one. The largest of the first eight
absolute responses is 139/973 = 1/7. -/
theorem calibrated_responses : raw calibrated 0 = 973 ∧
    [raw calibrated 1, raw calibrated 2, raw calibrated 3, raw calibrated 4,
     raw calibrated 5, raw calibrated 6, raw calibrated 7, raw calibrated 8] =
    [-139,-139,-47,125,139,139,139,139] := by decide +kernel

private theorem scaled143 :
    (∑ v ∈ (Icc 2 (4*143)).erase 143, numerator 143 calibrated v) = 0 := by
  set_option maxHeartbeats 600000 in decide +kernel

/-- A nonzero individual contribution survives complete signed cancellation. -/
theorem cancelled143 :
    offTarget 143 calibrated 973 = 0 ∧ term 143 calibrated 973 154 = -19 := by
  have point : numerator 143 calibrated 154 = -18487 := by decide +kernel
  rw [offTarget_eq, scaled143, term_eq, point]
  norm_num

end PrimeFactors.SignedGridExamples
