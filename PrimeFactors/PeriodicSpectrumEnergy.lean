import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! A finite interval detects a large response in a sum of periodic Fourier
modes even when their common period greatly exceeds the interval length. -/

namespace PrimeFactors.PeriodicSpectrumEnergy
open Finset
open scoped ComplexConjugate

noncomputable def value (S : Finset ℂ) (a : ℂ → ℂ) (k : ℕ) : ℂ :=
  ∑ z ∈ S, a z * z ^ k

private noncomputable def gram (T : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ range T, (z * conj w) ^ k

/-- Whole periods of a nonconstant root contribute zero. Only the final
incomplete period enters the bound. -/
theorem partial_sum {u : ℂ} {q : ℕ} (positive : 0 < q) (hne : u ≠ 1)
    (unit : ‖u‖ = 1) (root : u ^ q = 1) (T : ℕ) :
    ‖∑ k ∈ range T, u ^ k‖ ≤ q := by
  have modpow : u ^ (T % q) = u ^ T := by
    conv_rhs => rw [←Nat.mod_add_div T q, pow_add, pow_mul, root, one_pow, mul_one]
  have eq : (∑ k ∈ range T, u ^ k) = ∑ k ∈ range (T % q), u ^ k := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne : u - 1 ≠ 0)
    rw [geom_sum_mul, geom_sum_mul, modpow]
  rw [eq]
  calc
    _ ≤ ∑ k ∈ range (T % q), ‖u ^ k‖ := norm_sum_le ..
    _ = (T % q : ℕ) := by simp [norm_pow,unit]
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt T positive).le

private theorem gram_diag {z : ℂ} (unit : ‖z‖ = 1) (T : ℕ) :
    gram T z z = T := by simp [gram, Complex.mul_conj', unit]

private theorem gram_off {z w : ℂ} {m n : ℕ} (zm : z ^ m = 1) (wn : w ^ n = 1)
    (mp : 0 < m) (np : 0 < n) (zu : ‖z‖ = 1) (wu : ‖w‖ = 1) (ne : z ≠ w) (T : ℕ) :
    ‖gram T z w‖ ≤ (m * n : ℕ) := by
  apply partial_sum (Nat.mul_pos mp np)
  · intro eq
    have both := congrArg (fun v : ℂ => v * w) eq
    have inv : conj w * w = 1 := by rw [mul_comm, Complex.mul_conj', wu]; norm_num
    exact ne (by simpa only [mul_assoc, inv, mul_one, one_mul] using both)
  · simp [norm_mul, zu, wu]
  · have wq : (conj w) ^ n = 1 := by rw [←map_pow, wn, map_one]
    rw [mul_pow, pow_mul, zm, one_pow, one_mul, Nat.mul_comm, pow_mul, wq, one_pow]

private theorem expansion (S : Finset ℂ) (a : ℂ → ℂ) (T : ℕ) :
    (∑ k ∈ range T, ‖value S a k‖ ^ 2) =
      ∑ z ∈ S, ∑ w ∈ S, (a z * conj (a w) * gram T z w).re := by
  have cross (k : ℕ) : ‖value S a k‖ ^ 2 =
      ∑ z ∈ S, ∑ w ∈ S, (a z * conj (a w) * (z * conj w) ^ k).re := by
    calc
      _ = (value S a k * conj (value S a k)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      _ = _ := by
        simp only [value,map_sum,map_mul,map_pow,sum_mul,mul_sum,Complex.re_sum,mul_pow]
        rw [sum_comm]
        congr 1
        funext z
        congr 1
        funext w
        ring_nf
  simp_rw [cross]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [gram, mul_sum, Complex.re_sum]

private theorem unit_of_order {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) : ‖z‖ = 1 := by
  have p : ‖z‖ ^ m = 1 := by simpa [norm_pow] using congrArg norm hz
  rcases lt_trichotomy ‖z‖ 1 with low | eq | high
  · exact False.elim ((pow_lt_one₀ (norm_nonneg _) low hm.ne').ne p)
  · exact eq
  · exact False.elim ((one_lt_pow₀ high hm.ne').ne' p)

private theorem total_energy {B : ℕ} (S : Finset ℂ) (a : ℂ → ℂ) (T : ℕ)
    (orders : ∀ z ∈ S, ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ z ^ m = 1) :
    ((T : ℝ) - (B : ℝ)^2 * S.card) * (∑ z ∈ S, ‖a z‖ ^ 2) ≤
      ∑ k ∈ range T, ‖value S a k‖ ^ 2 := by
  classical
  let C := (B : ℝ)^2
  let W := ∑ z ∈ S, ‖a z‖
  have row (z : ℂ) (hz : z ∈ S) :
      (T : ℝ) * ‖a z‖ ^ 2 - (C * ‖a z‖) * W ≤
        ∑ w ∈ S, (a z * conj (a w) * gram T z w).re := by
    obtain ⟨m,mp,mb,zm⟩ := orders z hz
    have zu := unit_of_order mp zm
    calc
      _ = ∑ w ∈ S, ((if w = z then (T : ℝ) * ‖a z‖ ^ 2 else 0) -
          (C * ‖a z‖) * ‖a w‖) := by simp [sum_sub_distrib, ←mul_sum, W, hz]
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        by_cases eq : w = z
        · subst w
          rw [if_pos rfl, gram_diag zu, Complex.mul_conj]
          simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
            Complex.natCast_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq]
          have h : 0 ≤ (C * ‖a z‖) * ‖a z‖ := by dsimp [C]; positivity
          linarith only [h]
        · rw [if_neg eq, zero_sub]
          obtain ⟨n,np,nb,wn⟩ := orders w hw
          have g := gram_off zm wn mp np zu (unit_of_order np wn) (Ne.symm eq) T
          have gc : ‖gram T z w‖ ≤ C := g.trans (by
            dsimp [C]; rw [sq]; exact_mod_cast Nat.mul_le_mul mb nb)
          have term := Complex.abs_re_le_norm (a z * conj (a w) * gram T z w)
          rw [norm_mul,norm_mul,Complex.norm_conj] at term
          have lower := (abs_le.mp (term.trans
            (mul_le_mul_of_nonneg_left gc (mul_nonneg (norm_nonneg _) (norm_nonneg _))))).1
          linarith only [lower]
  have bound := sum_le_sum row
  rw [sum_sub_distrib, ←mul_sum, ←sum_mul, ←mul_sum] at bound
  rw [expansion]
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun z => ‖a z‖)
  have scaled := mul_le_mul_of_nonneg_left cs (sq_nonneg (B : ℝ))
  dsimp only [W,C] at bound
  linarith only [bound,scaled]

/-- In every block of length at least twice B^4, one response has magnitude
at least the reference magnitude divided by √(2 B²). The reference can be
arbitrarily far outside the observation block. -/
theorem window {B T : ℕ} (S : Finset ℂ) (a : ℂ → ℂ)
    (orders : ∀ z ∈ S, ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ z ^ m = 1)
    (card : S.card ≤ B ^ 2) (room : 2 * B ^ 4 ≤ T) (tp : 0 < T)
    (start ref : ℕ) :
    ∃ k ∈ range T, ‖value S a ref‖ ^ 2 ≤
      2 * (B : ℝ)^2 * ‖value S a (start+k)‖ ^ 2 := by
  let shifted := fun z => a z * z ^ start
  let E := ∑ z ∈ S, ‖a z‖ ^ 2
  have unit (z : ℂ) (hz : z ∈ S) : ‖z‖ = 1 := by
    obtain ⟨_,mp,_,p⟩ := orders z hz
    exact unit_of_order mp p
  have same (k : ℕ) : value S shifted k = value S a (start+k) := by
    simp only [value,shifted,pow_add,mul_assoc]
  have amplitude : ‖value S a ref‖ ≤ ∑ z ∈ S, ‖a z‖ := calc
    _ ≤ ∑ z ∈ S, ‖a z * z^ref‖ := norm_sum_le ..
    _ = _ := sum_congr rfl (fun z hz => by simp [norm_mul,norm_pow,unit z hz])
  have Epos : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have cauchy := sq_sum_le_card_mul_sum_sq (s := S) (f := fun z => ‖a z‖)
  have refbd : ‖value S a ref‖^2 ≤ (B : ℝ)^2 * E :=
    ((pow_le_pow_left₀ (norm_nonneg _) amplitude 2).trans cauchy).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card) Epos)
  have transformed : (∑ z ∈ S, ‖shifted z‖^2) = E :=
    sum_congr rfl (fun z hz => by simp [shifted,norm_mul,norm_pow,unit z hz])
  have mass := total_energy S shifted T orders
  rw [transformed] at mass
  simp_rw [same] at mass
  have dim : (S.card : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast card
  have budget : 2 * (B : ℝ)^4 ≤ T := by exact_mod_cast room
  have half : (T : ℝ) ≤ 2 * ((T : ℝ) - (B : ℝ)^2*S.card) := by
    nlinarith only [budget,mul_le_mul_of_nonneg_left dim (sq_nonneg (B : ℝ))]
  have sumBd : (T : ℝ)*E ≤ 2 * ∑ k ∈ range T, ‖value S a (start+k)‖^2 := by
    linarith only [mul_le_mul_of_nonneg_right half Epos, mass]
  obtain ⟨k,hk,best⟩ := (range T).exists_max_image
    (fun j => ‖value S a (start+j)‖^2) (nonempty_range_iff.mpr tp.ne')
  refine ⟨k,hk,?_⟩
  have most := sum_le_sum best
  simp only [sum_const,card_range,nsmul_eq_mul] at most
  have eBd : E ≤ 2 * ‖value S a (start+k)‖^2 := by
    apply (le_of_mul_le_mul_left _ (show 0 < (T:ℝ) by exact_mod_cast tp))
    linarith only [sumBd, most]
  linarith only [refbd,mul_le_mul_of_nonneg_left eBd (sq_nonneg (B:ℝ))]

end PrimeFactors.PeriodicSpectrumEnergy
