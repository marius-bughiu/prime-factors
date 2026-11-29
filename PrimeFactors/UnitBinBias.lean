import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Real.Irrational
import Mathlib.Tactic

/-! Finite classification of two unit-residue bins in the centered leading-mass
formula. The coefficient is specified below; this file does not assume or prove
an error estimate for a finite Fourier measurement. -/
namespace PrimeFactors.UnitBinBias
open Finset

/-- Only primes outside the fixed wheel {2,3} distinguish the Euler products. -/
noncomputable def support (m : ℕ) : Finset ℕ := m.primeFactors.filter (3 < ·)

private noncomputable def factor (p : ℕ) : ℚ := (p^2 : ℕ) / ((p^2 - 1 : ℕ) : ℚ)

noncomputable def correction (S : Finset ℕ) : ℚ := S.prod factor

private theorem positive {p : ℕ} (h : 1 < p) : 0 < factor p := by
  have hh : 0 < p^2-1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ p^2 by nlinarith)]
  unfold factor
  positivity

private theorem large_prime_avoids {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (oq : 3 < q) (le : q ≤ p) : ¬p ∣ q^2-1 := by
  have fac : q^2-1 = (q-1)*(q+1) := by
    have h : q-1+1=q := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ q^2 by nlinarith), congrArg (fun z => z*(q+1)) h]
  rw [fac]
  intro d
  rcases hp.dvd_mul.mp d with lower | upper
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) lower
  · by_cases eq : q=p
    · subst q
      exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp upper))
    · obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) upper

/-- A largest prime occurring in only one product precludes equality once
common factors have been canceled. -/
private theorem obstruction {S T : Finset ℕ} {p : ℕ} (pin : p ∈ S) (pout : p ∉ T)
    (good : ∀ q ∈ S ∪ T, q.Prime ∧ 3 < q ∧ q ≤ p) : correction S ≠ correction T := by
  have pp := (good p (mem_union_left _ pin)).1
  let num (U : Finset ℕ) := ∏ q ∈ U, q^2
  let den (U : Finset ℕ) := ∏ q ∈ U, (q^2-1)
  have form (U : Finset ℕ) : correction U = (num U : ℚ) / (den U : ℚ) := by
    simp only [correction, factor, num, den, prod_div_distrib, Nat.cast_prod, Nat.cast_pow]
  have dn (U : Finset ℕ) (sub : U ⊆ S ∪ T) : (den U : ℚ) ≠ 0 := by
    have pos : 0 < den U := prod_pos fun q hq => by
      have l := (good q (sub hq)).2.1
      have h : 1 < q^2 := by nlinarith
      omega
    exact_mod_cast pos.ne'
  intro same
  rw [form,form] at same
  have eq : num S * den T = num T * den S := by
    exact_mod_cast (div_eq_div_iff (dn S subset_union_left) (dn T subset_union_right)).mp same
  have pd : p ∣ num S := (dvd_pow_self p (by decide : 2 ≠ 0)).trans
    (dvd_prod_of_mem (fun q : ℕ => q^2) pin)
  have charge := dvd_mul_of_dvd_left pd (den T)
  rw [eq] at charge
  rcases pp.dvd_mul.mp charge with n | d
  · obtain ⟨q,hq,dq⟩ := (pp.prime.dvd_finset_prod_iff (fun q : ℕ => q^2)).mp n
    have qp := (good q (mem_union_right _ hq)).1
    exact pout (((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow dq)) ▸ hq)
  · obtain ⟨q,hq,dq⟩ := (pp.prime.dvd_finset_prod_iff (fun q : ℕ => q^2-1)).mp d
    obtain ⟨qp,oq,le⟩ := good q (mem_union_left _ hq)
    exact large_prime_avoids pp qp oq le dq

/-- The rational product ∏ p²/(p²−1) identifies the entire set of primes
above three, including when the two sets have common large primes. -/
theorem correction_injective {S T : Finset ℕ} (good : ∀ p ∈ S ∪ T, p.Prime ∧ 3 < p)
    (eq : correction S = correction T) : S = T := by
  classical
  let A := S \ T
  let B := T \ S
  let I := S ∩ T
  have left : correction A * correction I = correction S := by
    have diff : S \ I = A := by ext x; simp [I,A]
    simpa only [←diff,correction] using (prod_sdiff (f := factor) (inter_subset_left : I ⊆ S))
  have right : correction B * correction I = correction T := by
    have diff : T \ I = B := by ext x; simp [I,B]
    simpa only [←diff,correction] using (prod_sdiff (f := factor) (inter_subset_right : I ⊆ T))
  have ip : 0 < correction I := prod_pos (fun p hp => positive ((good p
    (mem_union_left _ (mem_inter.mp hp).1)).1.one_lt))
  have ab : correction A = correction B := mul_right_cancel₀ ip.ne' (left.trans (eq.trans right.symm))
  apply Classical.byContradiction
  intro neq
  have room : (A ∪ B).Nonempty := by
    apply Classical.byContradiction
    intro empty
    apply neq
    ext q
    constructor
    · intro hs
      by_contra ht
      exact empty ⟨q,mem_union_left _ (mem_sdiff.mpr ⟨hs,ht⟩)⟩
    · intro ht
      by_contra hs
      exact empty ⟨q,mem_union_right _ (mem_sdiff.mpr ⟨ht,hs⟩)⟩
  let p := (A∪B).max' room
  have pm : p ∈ A ∪ B := max'_mem _ _
  have gg : ∀ q ∈ A ∪ B, q.Prime ∧ 3 < q ∧ q ≤ p := by
    intro q hq
    have big : q ∈ S ∪ T := by simp [A,B] at hq ⊢; tauto
    exact ⟨(good q big).1,(good q big).2,le_max' _ q hq⟩
  rcases mem_union.mp pm with pa | pb
  · exact obstruction pa (fun hb => (mem_sdiff.mp pa).2 (mem_sdiff.mp hb).1) gg ab
  · exact obstruction (S := B) (T := A) pb (fun ha => (mem_sdiff.mp pb).2 (mem_sdiff.mp ha).1)
      (by simpa only [union_comm B A] using gg) ab.symm

private theorem supported {m p : ℕ} (h : p ∈ support m) : p.Prime ∧ 3 < p :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2⟩

private theorem correction_pos (m : ℕ) : 0 < correction (support m) :=
  prod_pos fun _ h => positive (supported h).1.one_lt

/-- Rational factor A(m) = (1/m)·∏_{p∣m}(1−1/p²), separated at 2 and 3. -/
noncomputable def sigmaScale (m : ℕ) : ℚ :=
  (if 2 ∣ m then 3/4 else 1) * (if 3 ∣ m then 8/9 else 1) / m / correction (support m)

/-- Rational factor B(m) for the reference σ(h)(u+1) at degrees h·u, with
all powers of two and three in h. The prime factorization of u is unnecessary. -/
noncomputable def referenceScale (m : ℕ) : ℚ :=
  (if 2 ∣ m then 1 else 4/3) * (if 3 ∣ m then 1 else 9/8) / m

/-- Twice the quadratic coefficient in the unit-residue leading-mass formula,
with z denoting ζ(2). No asymptotic error bound is assumed by the algebra below. -/
noncomputable def bias (z : ℝ) (m : ℕ) : ℝ := z * sigmaScale m - referenceScale m

private theorem scales {m : ℕ} (mp : 0 < m) :
    referenceScale m = sigmaScale m * (3/2) * correction (support m) := by
  have nz := (correction_pos m).ne'
  have mn : (m : ℚ) ≠ 0 := by exact_mod_cast mp.ne'
  unfold referenceScale sigmaScale
  split_ifs <;> field_simp [nz,mn] <;> ring

private theorem scale_pos {m : ℕ} (hm : 0 < m) : 0 < sigmaScale m := by
  have pos := correction_pos m
  unfold sigmaScale
  split_ifs <;> positivity

/-- Even an arbitrary finite family's rational coefficients must annihilate
the z and constant parts separately when z is irrational. -/
theorem independent {z : ℝ} (irr : Irrational z) (a b : ℚ) :
    z * a - b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have az : a = 0 := by
      by_contra nonzero
      have nz : (a : ℝ) ≠ 0 := by exact_mod_cast nonzero
      apply irr.ne_rat (b/a)
      rw [Rat.cast_div, eq_div_iff nz]
      linarith
    subst a
    simp at h
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,rfl⟩; simp

/-- For a finite family the two rational conservation laws are necessary and
sufficient, including mixtures of repeated periods and signed rational weights. -/
theorem family {ι : Type*} (I : Finset ι) (m : ι → ℕ) (w : ι → ℚ) {z : ℝ}
    (irr : Irrational z) :
    (∑ i ∈ I, (w i : ℝ)*bias z (m i)) = 0 ↔
      (∑ i ∈ I, w i*sigmaScale (m i)) = 0 ∧ (∑ i ∈ I, w i*referenceScale (m i)) = 0 := by
  rw [←independent irr]
  push_cast
  rw [mul_sum, ←sum_sub_distrib]
  apply Eq.congr_left
  apply sum_congr rfl
  intro i _
  unfold bias
  ring

/-- Canceling the leading coefficient with two unit bins determines the weight
ratio and requires exactly the same prime divisors above three for both periods. -/
theorem classify {z : ℝ} (irr : Irrational z) {m n : ℕ} (mp : 0 < m) (np : 0 < n)
    (u v : ℚ) (nonzero : u ≠ 0) :
    (u : ℝ) * bias z m = (v : ℝ) * bias z n ↔
      u*sigmaScale m = v*sigmaScale n ∧ support m = support n := by
  have convert : (u : ℝ) * bias z m = (v : ℝ) * bias z n ↔
      z * ((u*sigmaScale m - v*sigmaScale n : ℚ) : ℝ) -
        ((u*referenceScale m - v*referenceScale n : ℚ) : ℝ) = 0 := by
    push_cast
    unfold bias
    constructor <;> intro h <;> linarith only [h]
  rw [convert, independent irr, sub_eq_zero, sub_eq_zero]
  have ref (a : ℚ) {k : ℕ} (kp : 0 < k) : a*referenceScale k = (a*sigmaScale k*(3/2))*correction (support k) := by
    rw [scales kp]; ring
  constructor
  · rintro ⟨a,b⟩
    rw [ref u mp,ref v np,←a] at b
    have nz : u*sigmaScale m*(3/2) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero nonzero (scale_pos mp).ne') (by norm_num)
    apply And.intro a
    apply correction_injective _ (mul_left_cancel₀ nz b)
    intro p hp
    rcases mem_union.mp hp with s | t
    · exact supported s
    · exact supported t
  · rintro ⟨a,sets⟩
    exact ⟨a,by rw [ref u mp,ref v np,a,sets]⟩

/-- The two periods of the retrospectively chosen control have different
outside prime supports, so no nonzero rational rescaling centers this model. -/
theorem distinct_13_12 {z : ℝ} (irr : Irrational z) (u v : ℚ) (hu : u ≠ 0) :
    (u : ℝ)*bias z 13 ≠ (v : ℝ)*bias z 12 := by
  intro h
  have eq := ((classify irr (by decide) (by decide) u v hu).mp h).2
  have xin : 13 ∈ support 13 := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,dvd_rfl,by decide⟩,by decide⟩
  rw [eq] at xin
  exact (by decide : ¬13 ∣ 12) (Nat.dvd_of_mem_primeFactors (mem_filter.mp xin).1)

/-- These two different periods have the same outside prime support. The
relative weights 3 and 8 cancel both scales, for any value of z. -/
theorem compatible_13_26 (z : ℝ) : 3*bias z 13 = 8*bias z 26 := by
  have p2 : Nat.Prime 2 := by decide
  have p13 : Nat.Prime 13 := by decide
  have x : support 13 = {13} := by norm_num [support, p13.primeFactors]; decide
  have y : support 26 = {13} := by
    norm_num [support,show (26:ℕ)=2*13 by decide,Nat.primeFactors_mul (by decide : (2:ℕ)≠0)
      (by decide : (13:ℕ)≠0),p2.primeFactors,p13.primeFactors]
    decide
  rw [bias,bias,show sigmaScale 13 = 168/2197 by norm_num [sigmaScale,x,correction,factor],
    show sigmaScale 26 = 63/2197 by norm_num [sigmaScale,y,correction,factor],
    show referenceScale 13 = 3/26 by decide +kernel,
    show referenceScale 26 = 9/208 by decide +kernel]
  push_cast
  ring

/-- At degree 4N the target's four multiples have respective divisor-sum
weights 1, 3, 4 and 7. Each bin retains the multiples in its residue class. -/
noncomputable def targetGain (m r n : ℕ) : ℤ :=
  (if n%m = r then 1 else 0) + (if (2*n)%m = r then 3 else 0) +
  (if (3*n)%m = r then 4 else 0) + (if (4*n)%m = r then 7 else 0)

theorem gain_congr {m a b : ℕ} (eq : Nat.ModEq m a b) (r : ℕ) :
    targetGain m r a = targetGain m r b := by
  unfold targetGain
  rw [show a%m=b%m from eq,show (2*a)%m=(2*b)%m from eq.mul_left 2,
    show (3*a)%m=(3*b)%m from eq.mul_left 3,show (4*a)%m=(4*b)%m from eq.mul_left 4]

/-- Taking r=N mod 26 covers both rules for inputs coprime to 26. Residues
9r mod 13 and 25r mod 26 represent −4r and −r respectively. -/
theorem relative_gains : ∀ r ∈ range 26, r.Coprime 26 →
    targetGain 13 (4*r%13) r - targetGain 13 (9*r%13) r = 7 ∧
    3*targetGain 13 (4*r%13) r - 8*targetGain 26 (25*r%26) r = 21 := by decide +kernel

end PrimeFactors.UnitBinBias
