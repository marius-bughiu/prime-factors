import PrimeFactors.SumResiduePrimePairs
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # An interval character sum from Lee's GRH theta estimate

For the explicit modulus and prime sample of `SumResiduePrimePairs`, a bound on
the logarithm-weighted prime prefixes implies a bound on the unweighted sum of
each nonprincipal character. The external analytic input is the nonprincipal
case of Corollary 4.4 of Ethan Simpson Lee, [*The prime number theorem for primes
in arithmetic progressions at large values*](https://arxiv.org/pdf/2301.13457v2#page=16),
with Table 5 at log(x₀) = 500. Lee assumes the generalized Riemann hypothesis
for Dirichlet L-functions. Here the inequality is a premise, and the finite
summation by parts, sample endpoints, and all numerical estimates are proved.
-/

namespace PrimeFactors.PrimePairTwistBound

open Finset Real MixedPrefixSample SumResiduePrimePairs
open scoped BigOperators

set_option exponentiation.threshold 8192

/-- The least allowed prime candidate; the upper endpoint is excluded. -/
def first : ℕ := (283*X+199)/200

private theorem endpoints : 2^1023 ≤ first-1 ∧ first < 2^1024 := by decide +kernel

private theorem interval_eq : upperPrimes = (Ico first (2^1024)).filter Nat.Prime := by
  ext p
  simp only [upperPrimes, primes, mem_filter, mem_Ico]
  have hx : X ≤ first := by decide +kernel
  have hu : 2*X = 2^1024 := by decide +kernel
  have hf : 283*X ≤ 200*p ↔ first ≤ p := by unfold first; omega
  rw [hu,hf]
  constructor
  · rintro ⟨⟨⟨_,hi⟩,pr⟩,lo⟩; exact ⟨⟨lo,hi⟩,pr⟩
  · rintro ⟨⟨lo,hi⟩,pr⟩; exact ⟨⟨⟨hx.trans lo,hi⟩,pr⟩,lo⟩

private noncomputable def term (z : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j.Prime then log (j:ℝ) • z j else 0

/-- The prime sum weighted by the natural logarithm, including the endpoint. -/
noncomputable def theta (z : ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ j ∈ range (x+1), term z j

/-- The specialized external assertion at x₀ = exp 500, with the three
tabulated constants from Lee's nonprincipal case. -/
def LeeThetaInput : Prop :=
  ∀ χ : DirichletCharacter ℂ modulus, χ ≠ 1 → ∀ x : ℕ,
    (3 ≤ modulus) → exp 10 ≤ exp 500 → (modulus:ℝ) ≤ exp 500 → exp 500 ≤ (x:ℝ) →
    ‖theta (fun n => χ n) x‖ ≤
      (log (x:ℝ)/(8*π) + log (modulus:ℝ)/(2*π) + 1.44270 - 12.03749)
        * √(x:ℝ) * log (x:ℝ) - 67.469 * √(x:ℝ) - 1.66057 * 10^112

private theorem log_lower {x : ℕ} (hx : 2^1023 ≤ x) : 512 ≤ log (x:ℝ) := by
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^1023) (by exact_mod_cast hx : (2:ℝ)^1023 ≤ (x:ℝ))
  rw [Real.log_pow] at h
  norm_num1 at h
  linarith [Real.log_two_gt_d9]

private theorem modulus_log : log (modulus:ℝ) ≤ 355 := by
  have hm : modulus ≤ 2^511 := by decide +kernel
  have mp : 0 < modulus := by decide +kernel
  have h := Real.log_le_log (by exact_mod_cast mp : 0 < (modulus:ℝ))
    (by exact_mod_cast hm : (modulus:ℝ) ≤ 2^511)
  rw [Real.log_pow] at h
  norm_num1 at h
  linarith [Real.log_two_lt_d9]

/-- A uniform bound on each weighted prime prefix needed for the Abel sum. -/
theorem theta_bound (input : LeeThetaInput) (χ : DirichletCharacter ℂ modulus)
    (hχ : χ ≠ 1) {x : ℕ} (lo : first-1 ≤ x) (hi : x ≤ 2^1024) :
    ‖theta (fun n => χ n) x‖ ≤ (2:ℝ)^528 := by
  have lower := log_lower (endpoints.1.trans lo)
  have xp : 0 < x := by have := endpoints.1.trans lo; omega
  have mp : 0 < modulus := by decide +kernel
  have hp := input χ hχ x (by decide +kernel) (Real.exp_le_exp.mpr (by norm_num))
    ((Real.log_le_iff_le_exp (by exact_mod_cast mp)).mp (modulus_log.trans (by norm_num)))
    ((Real.le_log_iff_exp_le (by exact_mod_cast xp)).mp (by linarith))
  have upper := Real.log_le_log (by exact_mod_cast xp : 0 < (x:ℝ))
    (by exact_mod_cast hi : (x:ℝ) ≤ 2^1024)
  rw [Real.log_pow] at upper
  norm_num1 at upper
  have lx : log (x:ℝ) ≤ 710 := by linarith [Real.log_two_lt_d9]
  have p1 : log (x:ℝ)/(8*π) ≤ 30 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_three]
  have p2 : log (modulus:ℝ)/(2*π) ≤ 60 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_three, modulus_log]
  have sq : √(x:ℝ) ≤ 2^512 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by rw [← pow_mul]; exact_mod_cast hi⟩
  have coef : log (x:ℝ)/(8*π) + log (modulus:ℝ)/(2*π) + 1.44270 - 12.03749 ≤ 90 := by
    linarith only [p1,p2]
  have weighted := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right coef (Real.sqrt_nonneg (x:ℝ))) (by linarith only [lower] : 0 ≤ log (x:ℝ))
  have major := mul_le_mul (mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤90)) lx
    (by linarith only [lower]) (by positivity)
  calc
    ‖theta (fun n => χ n) x‖ ≤ _ := hp
    _ ≤ 90 * √(x:ℝ) * log (x:ℝ) := by linarith only [weighted,Real.sqrt_nonneg (x:ℝ)]
    _ ≤ 90 * (2:ℝ)^512 * 710 := major
    _ ≤ 2^528 := by norm_num

/-- Finite Abel summation for positive nonincreasing weights. Both prefix
endpoints and every interior prefix contribute to the triangle inequality. -/
theorem abel_bound (g : ℕ → ℂ) (w : ℕ → ℝ) {l h : ℕ} (lh : l < h) {B : ℝ}
    (weight : ∀ i, l ≤ i → i < h → 0 ≤ w i)
    (decr : ∀ i, l ≤ i → i+1 < h → w (i+1) ≤ w i)
    (bound : ∀ i, l ≤ i → i ≤ h → ‖∑ j ∈ range i, g j‖ ≤ B) :
    ‖∑ i ∈ Ico l h, w i • g i‖ ≤ 2 * B * w l := by
  let G (i : ℕ) := ∑ j ∈ range i, g j
  have endpoint (i j : ℕ) (hi : l ≤ i) (hi' : i < h) (hj : l ≤ j) (hj' : j ≤ h) :
      ‖w i • G j‖ ≤ w i * B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight i hi hi')]
    exact mul_le_mul_of_nonneg_left (bound j hj hj') (weight i hi hi')
  have interior (i : ℕ) (hi : i ∈ Ico l (h-1)) :
      ‖(w (i+1) - w i) • G (i+1)‖ ≤ (w i - w (i+1))*B := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    have d := decr i a (by omega)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr d),neg_sub]
    exact mul_le_mul_of_nonneg_left (bound (i+1) (by omega) (by omega)) (sub_nonneg.mpr d)
  have total := (norm_sum_le _ _).trans (sum_le_sum interior)
  rw [← sum_mul] at total
  have tel : ∑ i ∈ Ico l (h-1), (w i - w (i+1)) = w l - w (h-1) := by
    have t := Finset.sum_Ico_sub w (show l ≤ h-1 by omega)
    simp_rw [← neg_sub (w (_+1)) (w _)]
    rw [sum_neg_distrib,t,neg_sub]
  rw [tel] at total
  rw [sum_Ico_by_parts w g lh]
  change ‖w (h-1) • G h - w l • G l - _‖ ≤ _
  have tri := (norm_sub_le (w (h-1) • G h - w l • G l) _).trans
    (add_le_add (norm_sub_le _ _) total)
  have left := endpoint (h-1) h (by omega) (by omega) lh.le le_rfl
  have right := endpoint l l le_rfl lh le_rfl lh.le
  linarith only [tri,left,right]

/-- The unweighted character sum on precisely the project's prime sample.
The weighted input is used for individual characters. -/
theorem upper_prime_twist (input : LeeThetaInput) (χ : DirichletCharacter ℂ modulus)
    (hχ : χ ≠ 1) : ‖∑ p ∈ upperPrimes, χ p‖ ≤ (2:ℝ)^520 := by
  let z : ℕ → ℂ := fun n => χ n
  let w : ℕ → ℝ := fun i => (log (i:ℝ))⁻¹
  have lo {i : ℕ} (hi : first ≤ i) : 512 ≤ log (i:ℝ) :=
    log_lower ((endpoints.1.trans (Nat.sub_le _ _)).trans hi)
  have eq : (∑ i ∈ Ico first (2^1024), w i • term z i) = ∑ p ∈ upperPrimes, χ p := by
    rw [interval_eq, sum_filter]
    apply sum_congr rfl
    intro i hi
    have lp : 0 < log (i:ℝ) := by linarith only [lo (mem_Ico.mp hi).1]
    by_cases pr : i.Prime
    · simp only [term,if_pos pr,w,smul_smul,inv_mul_cancel₀ (ne_of_gt lp),one_smul,z]
    · simp only [term,if_neg pr,smul_zero]
  have prefix_bound (i : ℕ) (low : first ≤ i) (high : i ≤ 2^1024) :
      ‖∑ j ∈ range i, term z j‖ ≤ (2:ℝ)^528 := by
    have ip : 1 ≤ i := by have := endpoints.1; omega
    have b := theta_bound input χ hχ (x := i-1) (by omega) (by omega)
    simpa only [theta,Nat.sub_add_cancel ip,z] using b
  have positive {i : ℕ} (hi : first ≤ i) : 0 < (i:ℝ) := by
    have := endpoints.1
    have ip : 0 < i := by omega
    exact_mod_cast ip
  have result := abel_bound (term z) w endpoints.2
    (fun i hi _ => inv_nonneg.mpr (by linarith only [lo hi]))
    (fun i hi _ => inv_anti₀ (by linarith only [lo hi] : 0 < log (i:ℝ))
      (Real.log_le_log (positive hi)
        (by exact_mod_cast Nat.le_succ i))) prefix_bound
  rw [eq] at result
  have wcap : w first ≤ (512:ℝ)⁻¹ := inv_anti₀ (by norm_num) (lo le_rfl)
  exact result.trans ((mul_le_mul_of_nonneg_left wcap (by positivity)).trans (by norm_num))

end PrimeFactors.PrimePairTwistBound
