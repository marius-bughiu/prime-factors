import PrimeFactors.MixedPrefixLine
import PrimeFactors.QuotientStripLocalization

/-! A bounded rational approximation to the slope D/A² and the exact integers
where the resulting function p*x+q*D/x crosses a given strict threshold. -/
namespace PrimeFactors.ReciprocalSlopeApproximation

/-- For positive A and L, even when the slope is zero, there is a natural
numerator and a positive denominator. On the grouped range A² ≤ D the numerator
is also positive. The bound improves 1/L to 1/(L+1). -/
theorem weights (D : ℕ) {A L : ℕ} (ap : 0 < A) (lp : 0 < L) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ L ∧ (A^2 ≤ D → 1 ≤ p) ∧
      |(p : ℚ) - q*((D : ℚ)/A^2)| ≤ 1/((L : ℚ)+1) := by
  let s : ℚ := (D : ℚ)/A^2
  obtain ⟨q,p,qp,cap,approx⟩ := MixedPrefixLine.weights_exist s lp
  have qrat : (1 : ℚ) ≤ q := by exact_mod_cast (show (1:ℤ) ≤ q by omega)
  have sp : 0 ≤ s := by dsimp [s]; positivity
  have small : (1 : ℚ)/((L : ℚ)+1) < 1 := (div_lt_one (by positivity)).mpr (by
    have : (0:ℚ) < L := by exact_mod_cast lp
    linarith)
  have near := (le_abs_self ((q:ℚ)*s - p)).trans_lt (approx.trans_lt small)
  have pn : 0 ≤ p := by
    by_contra! neg
    have : (p:ℚ) ≤ -1 := by exact_mod_cast (show p ≤ -1 by omega)
    linarith [mul_nonneg (zero_le_one.trans qrat) sp]
  have pc : (p.toNat : ℚ) = (p : ℚ) := by exact_mod_cast Int.toNat_of_nonneg pn
  have qc : (q.toNat : ℚ) = (q : ℚ) := by exact_mod_cast Int.toNat_of_nonneg qp.le
  refine ⟨p.toNat,q.toNat,by omega,by omega,?_,?_⟩
  · intro grouped
    have sad : 1 ≤ s := (one_le_div (by positivity : (0 : ℚ) < A^2)).mpr (by exact_mod_cast grouped)
    have one : (1 : ℚ) ≤ q*s := by simpa using mul_le_mul qrat sad zero_le_one (zero_le_one.trans qrat)
    by_contra! zero
    have : p = 0 := by omega
    rw [this] at near
    norm_num at near
    linarith
  · rw [pc,qc,abs_sub_comm]; exact approx

/-- The same witnesses satisfy an integer condition that a block evaluator can
check using only multiplication, subtraction and comparison. -/
theorem integer_certificate (D : ℕ) {A L : ℕ} (ap : 0 < A) (lp : 0 < L) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ L ∧ (A^2 ≤ D → 1 ≤ p) ∧
      |(p : ℤ)*A^2 - q*D| * ((L : ℤ)+1) ≤ A^2 := by
  obtain ⟨p,q,qp,cap,pp,err⟩ := weights D ap lp
  have scale : (0 : ℚ) < A^2 := by positivity
  have scaled := (le_div_iff₀ (by positivity : (0 : ℚ) < L+1)).mp err
  have form : (p : ℚ)*A^2 - q*D = ((p : ℚ)-q*((D : ℚ)/A^2))*A^2 := by
    field_simp
  refine ⟨p,q,qp,cap,pp,?_⟩
  have bound : |(p : ℚ)*A^2 - q*D| * ((L : ℚ)+1) ≤ A^2 := by
    rw [form,abs_mul,abs_of_pos scale,mul_right_comm]
    simpa using mul_le_mul_of_nonneg_right scaled scale.le
  exact_mod_cast bound

/-- Completing the square preserves a strict crossing at positive x and p. -/
theorem below_iff {p q D x c : ℚ} (pp : 0 < p) (xp : 0 < x) :
    p*x + q*D/x < c ↔ (2*p*x-c)^2 < c^2-4*p*q*D := by
  rw [←lt_sub_iff_add_lt', div_lt_iff₀ xp]
  have identity : c^2-4*p*q*D-(2*p*x-c)^2 = (4*p)*((c-p*x)*x-q*D) := by ring
  rw [←sub_pos, ←mul_pos_iff_of_pos_left (by positivity : 0 < 4*p), ←identity]
  exact sub_pos

/-- Comparing a floored level with an integer threshold gives the same
strict comparison as the original rational function. -/
theorem floor_below {p q D x c : ℤ} (xp : 0 < x) :
    p*x + q*D/x < c ↔ (p : ℚ)*x + q*(D : ℚ)/x < c := by
  rw [←lt_sub_iff_add_lt', Int.ediv_lt_iff_lt_mul xp,
    ←lt_sub_iff_add_lt', div_lt_iff₀ (by exact_mod_cast xp : (0 : ℚ) < x)]
  exact_mod_cast Iff.rfl

/-- For positive integer x the strict sublevel set is a single integer interval.
A nonpositive discriminant makes it empty. Subtracting one before the square
root excludes points exactly on the threshold. Endpoints use signed floor division. -/
theorem integer_band {p q D x c : ℤ} (pp : 0 < p) (xp : 0 < x) :
    (p : ℚ)*x + q*(D : ℚ)/x < c ↔
      let Δ := c^2-4*p*q*D
      let s : ℤ := (Δ-1).toNat.sqrt
      0 < Δ ∧ -((s-c)/(2*p)) ≤ x ∧ x ≤ (c+s)/(2*p) := by
  rw [below_iff (by exact_mod_cast pp) (by exact_mod_cast xp)]
  have cast : ((2*(p:ℚ)*x-c)^2 < (c:ℚ)^2-4*p*q*D) ↔ (2*p*x-c)^2 < c^2-4*p*q*D := by
    exact_mod_cast Iff.rfl
  rw [cast]
  dsimp only
  have discrete : (2*p*x-c)^2 < c^2-4*p*q*D ↔
      (2*p*x + -c)^2 ≤ c^2-4*p*q*D-1 := by rw [sub_eq_add_neg (2*p*x) c]; omega
  rw [discrete, QuotientStripLocalization.rounded_window (by positivity : 0 < 2*p)]
  simp only [sub_neg_eq_add, add_comm (-c), ←sub_eq_add_neg]
  constructor <;> rintro ⟨h,l,r⟩ <;> exact ⟨by omega,by simpa [add_comm,sub_eq_add_neg] using l,
    by simpa [add_comm] using r⟩

/-- An illustrative width-12 block for D=2²⁴−5 starts at 3072. The fourth convergent qualifies and the next exceeds the cap. -/
theorem example_convergents :
    ((16777211:ℝ)/3072^2).convergent 3 = 16/9 ∧
    ((16777211:ℝ)/3072^2).convergent 4 = 372823/209713 ∧
    |(16:ℤ)*3072^2 - 9*16777211| * (12+1) = 585 ∧ 585 ≤ (3072:ℤ)^2 := by
  norm_num [Real.convergent,Int.fract]

/-- The sublevel at 98304 consists of the three consecutive integers
3071, 3072, 3073. Intersecting with [3072,3083] retains the first two rows. -/
theorem example_band {x : ℤ} (xp : 0 < x) :
    (16:ℚ)*x + 9*16777211/x < 98304 ↔ 3071 ≤ x ∧ x ≤ 3073 := by
  have eq := integer_band (p := 16) (q := 9) (D := 16777211) (c := 98304) (by decide) xp
  have root : (2879:ℕ).sqrt = 53 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  refine eq.trans ?_
  change (0 < (2880:ℤ) ∧ -((((2879:ℕ).sqrt:ℤ)-98304)/32) ≤ x ∧
    x ≤ (98304+((2879:ℕ).sqrt:ℤ))/32) ↔ _
  rw [root]
  norm_num

end PrimeFactors.ReciprocalSlopeApproximation
