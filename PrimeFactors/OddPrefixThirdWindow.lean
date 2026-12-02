import PrimeFactors.OddPrefixSineSites
import PrimeFactors.ThirdGridFlatProfiles

/-! # A trigonometric window for the first third of the odd prefix grid

At an omitted middle-third site the real part of its additive character lies
between -1 and -1/2. The quadratic Chebyshev polynomial below is bounded in
absolute value throughout precisely the region needed by the energy estimate. -/

namespace PrimeFactors.OddPrefixThirdWindow

open Finset OddPrefixSineWave OddPrefixShiftKernel ThirdGridFlatProfiles
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery

noncomputable def window {d : ℕ} [NeZero d] (t : ZMod d) : ℝ :=
  2*(3+4*(ZMod.stdAddChar (2*t)).re)^2-1

private theorem phase {d : ℕ} [NeZero d] (j : ZMod d) :
    (ZMod.stdAddChar j).re=Real.cos (2*Real.pi*j.val/d) := by
  let t:ℝ:=2*Real.pi*j.val/d
  have h : ZMod.stdAddChar j=Complex.exp ((t:ℂ)*Complex.I) := by
    have e:=ZMod.stdAddChar_coe (N:=d) (j.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at e
    rw [e]; push_cast [t]; congr 1; ring
  change (ZMod.stdAddChar j).re=Real.cos t
  rw [h,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

private theorem low_cos {d : ℕ} [NeZero d] {j : ZMod d} (lo : d≤3*j.val) (hi : 2*j.val≤d) :
    (ZMod.stdAddChar j).re≤ -(1/2:ℝ) := by
  have dp : (0:ℝ)<d:=by exact_mod_cast NeZero.pos d
  have low : (d:ℝ)≤3*j.val:=by exact_mod_cast lo
  have high : 2*(j.val:ℝ)≤d:=by exact_mod_cast hi
  rw [phase]
  have bound:=Real.cos_le_cos_of_nonneg_of_le_pi (x:=Real.pi-Real.pi/3) (y:=2*Real.pi*j.val/d)
    (by linarith only [Real.pi_pos]) ((div_le_iff₀ dp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left high Real.pi_pos.le]))
    ((le_div_iff₀ dp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left low Real.pi_pos.le]))
  rwa [Real.cos_pi_sub,Real.cos_pi_div_three] at bound

private theorem small_on_missing {d : ℕ} [NeZero d] (lo : Odd d) {t : ZMod d}
    (jpos : 2*t≠0) (late : cutoff d<(2*t).val) (back : cutoff d<(-(2*t)).val) : (window t)^2≤1 := by
  let j:=2*t
  haveI : NeZero j:=⟨jpos⟩
  have ref:=ZMod.val_neg_of_ne_zero j
  have parity:=Nat.odd_iff.mp lo
  change cutoff d<j.val at late
  change cutoff d<(-j).val at back
  have r : (ZMod.stdAddChar j).re≤ -(1/2:ℝ) := by
    by_cases first : 2*j.val≤d
    · exact low_cos (by dsimp [cutoff] at late; omega) first
    · have h:=low_cos (j:= -j) (by dsimp [cutoff] at back; omega) (by omega)
      rwa [←conjugate,Complex.conj_re] at h
  have base : -1≤(ZMod.stdAddChar j).re := by rw [phase]; exact Real.neg_one_le_cos _
  have small : (3+4*(ZMod.stdAddChar j).re)^2≤1 := by
    nlinarith only [mul_nonneg (show 0≤1-(3+4*(ZMod.stdAddChar j).re) by linarith)
      (show 0≤1+(3+4*(ZMod.stdAddChar j).re) by linarith)]
  change (2*(3+4*(ZMod.stdAddChar j).re)^2-1)^2≤1
  nlinarith only [mul_nonneg (sq_nonneg (3+4*(ZMod.stdAddChar j).re)) (sub_nonneg.mpr small)]

/-- Agreement at the first ceil(d/3) sites bounds the pointwise squared
weighted signal, including sites where the signed product is negative. -/
theorem square_bound {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b c e : (ZMod d)ˣ)
    (same : ∀j : ℕ, 0<j → j≤cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (t : ZMod d) :
    let f:=signal a.val b.val c.val e.val t
    (window t*(16*f))^2≤16*(window t)^2*(16*f)+512 := by
  let f:=signal a.val b.val c.val e.val t
  change (window t*(16*f))^2≤16*(window t)^2*(16*f)+512
  have unit := abs_le.mp (signal_le_one a.val b.val c.val e.val t)
  change -1≤f ∧ f≤1 at unit
  by_cases neg : f<0
  · have off:=(OddPrefixSineSites.negative_iff lo a b c e t).mp neg
    let j:=2*t
    have nz : j≠0:=by intro zero; simp [show 2*t=0 from zero,column] at off
    have missed {x : ZMod d} (nonzero : x≠0)
        (different : column a x+column b x≠column c x+column e x) : cutoff d<x.val := by
      by_contra! h
      have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr nonzero)
      exact different (by simpa only [ZMod.natCast_zmod_val] using same x.val xp h)
    have back : column a (-j)+column b (-j)≠column c (-j)+column e (-j) := by
      simp only [PrimeFactors.OddPrimePrefixRecovery.opposite lo _ nz]
      intro same'
      apply off
      linear_combination same'
    have wt := small_on_missing lo nz (missed nz off) (missed (neg_ne_zero.mpr nz) back)
    have charge : f^2-f≤2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr unit.2) (show 0≤1+f by linarith),unit.1]
    nlinarith only [mul_le_mul_of_nonneg_left charge (sq_nonneg (window t)),wt]
  · have low:=le_of_not_gt neg
    nlinarith only [mul_nonneg (sq_nonneg (window t)) (mul_nonneg low (sub_nonneg.mpr unit.2))]

end PrimeFactors.OddPrefixThirdWindow
