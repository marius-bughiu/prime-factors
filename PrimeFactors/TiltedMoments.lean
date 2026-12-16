import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! A finite coefficient form of scaled remainder trees with translated subtrees. -/
namespace PrimeFactors.TiltedMoments

open Polynomial Finset
noncomputable section

variable {R : Type*} [CommRing R]

/-- At the root we prepare a truncated inverse. The precision doubles even in a ring. -/
theorem newton {p a : R[X]} {n : ℕ} (h : X^n ∣ 1-p*a) :
    X^(n+n) ∣ 1-p*(a*(2-p*a)) := by
  rw [pow_add,show 1-p*(a*(2-p*a))=(1-p*a)*(1-p*a) by ring]
  exact mul_dvd_mul h h

/-- Cutting an inverse approximation back to its known precision is harmless. -/
theorem truncate_inverse {p a b : R[X]} {n : ℕ} (h : X^n ∣ 1-p*a) (cut : X^n ∣ a-b) :
    X^n ∣ 1-p*b := by
  rw [show 1-p*b = (1-p*a)+p*(a-b) by ring]
  exact dvd_add h (dvd_mul_of_dvd_right cut _)

/-- The numerator supplies all the leading zero padding. The inverse needs
only one more coefficient than the true degree, independently of T. -/
theorem prepare {p a : R[X]} (f : R[X]) {T : ℕ} (size : f.natDegree ≤ T)
    (h : X^(f.natDegree+1) ∣ 1-p*a) (i : ℕ) (hi : i ≤ T) :
    (p*(a * reflect T f)).coeff i = f.coeff (T-i) := by
  have pad : X^(T-f.natDegree) ∣ reflect T f := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have total : X^(T+1) ∣ (1-p*a)*reflect T f := by
    rw [show T+1=f.natDegree+1+(T-f.natDegree) by omega,pow_add]
    exact mul_dvd_mul h pad
  have v := X_pow_dvd_iff.mp total i (by omega)
  rw [sub_mul,one_mul,mul_assoc,coeff_sub,coeff_reflect,revAt_le hi] at v
  exact (sub_eq_zero.mp v).symm

private theorem telescope (h : R[X]) (x : R) (T : ℕ) :
    ∑ i ∈ range (T+1), ((1-C x*X)*h).coeff (T-i) * x^i = h.coeff T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ']
    have rem : ∑ i ∈ range (T+1), ((1-C x*X)*h).coeff (T+1-(i+1)) * x^(i+1) =
        h.coeff T * x := by
      rw [← ih, sum_mul]
      simp only [Nat.add_sub_add_right,pow_succ,mul_assoc]
    rw [rem,Nat.sub_zero,pow_zero,mul_one,sub_mul,one_mul,mul_assoc,coeff_sub,
      coeff_C_mul,mul_comm X h,coeff_mul_X]
    ring

/-- At a leaf the retained coefficient is the value at the leaf's key. -/
theorem leaf {f h : R[X]} {T : ℕ} (x : R) (size : f.natDegree ≤ T)
    (series : ∀ i ≤ T, ((1-C x*X)*h).coeff i = f.coeff (T-i)) :
    h.coeff T = f.eval x := by
  rw [← telescope h x T,eval_eq_sum_range]
  calc
    _ = ∑ i ∈ range (T+1), f.coeff i * x^i := by
      apply sum_congr rfl
      intro i hi
      have l := mem_range.mp hi
      rw [series _ (by omega),Nat.sub_sub_self (by omega)]
    _ = _ := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ size))
      intro i _ h
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using h),zero_mul]

/-- A relative window of d coefficients in descending order, allowing an
accumulated translation c. At an untranslated node c is one. -/
def Window (T d : ℕ) (c : R) (localV full : R[X]) : Prop :=
  ∀ j < d, localV.coeff (T-j) = c^j * full.coeff (T-j)

/-- Multiplying by the sibling consumes exactly its share of the window.
The sibling in the full tree has its i-th coefficient multiplied by c^i. -/
theorem push {T d e : ℕ} {c : R} {h H : R[X]} (B B' : R[X])
    (win : Window T (d+e) c h H) (bound : B.natDegree ≤ e)
    (shift : ∀ i, B'.coeff i = c^i * B.coeff i) :
    Window T d c (B*h) (B'*H) := by
  intro j hj
  rw [coeff_mul,coeff_mul,Finset.mul_sum]
  apply sum_congr rfl
  rintro ⟨i,k⟩ hk
  have eq : i+k=T-j := mem_antidiagonal.mp hk
  simp only [shift]
  by_cases small : i ≤ e
  · have l : j+i < d+e := by omega
    have r : T-(j+i)=k := by omega
    have w := win _ l
    rw [r, pow_add] at w
    rw [w]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < i by omega)]
    ring

/-- Normalize the translated right child after extracting its window. -/
theorem translate {T d : ℕ} {c b : R} {g h H : R[X]}
    (win : Window T d c h H) (update : Window T d b g h) :
    Window T d (b*c) g H := by
  intro j hj
  rw [update j hj,win j hj,mul_pow,mul_assoc]

theorem read {T : ℕ} {c : R} {h H : R[X]} (win : Window T 1 c h H) :
    h.coeff T = H.coeff T := by simpa using win 0 (by decide)

private theorem scale_coeff (p : R[X]) (c : R) (i : ℕ) :
    (p.comp (C c*X)).coeff i = c^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split <;> first | subst i; ring | ring

/-- Translated reversed products have exactly the coefficient scaling used by push. -/
theorem sibling {ι : Type*} (S : Finset ι) (x : ι → R) (c : R) (i : ℕ) :
    (∏ j ∈ S, (1-C (c*x j)*X)).coeff i =
      c^i * (∏ j ∈ S, (1-C (x j)*X)).coeff i := by
  rw [← scale_coeff,Polynomial.prod_comp]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [sub_comp,one_comp,mul_comp,C_comp,X_comp,map_mul]
  ring

/-- The full numerator at a leaf is the initialized polynomial times all sibling
factors on its path. No pairwise distinctness or primality assumption is needed. -/
theorem full_leaf {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → R)
    {j : ι} (hj : j ∈ S) {f a : R[X]} {T : ℕ} (size : f.natDegree ≤ T)
    (inv : X^(f.natDegree+1) ∣ 1-(∏ i ∈ S, (1-C (x i)*X))*a) :
    ((∏ i ∈ S.erase j, (1-C (x i)*X)) * (a * reflect T f)).coeff T = f.eval (x j) := by
  apply leaf _ size
  intro k hk
  rw [← mul_assoc,Finset.mul_prod_erase S (fun i => (1-C (x i)*X)) hj]
  exact prepare f size inv k hk

end
end PrimeFactors.TiltedMoments
