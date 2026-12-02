import PrimeFactors.OddPrefixThirdSpectrum
import PrimeFactors.BoxSmoothedJacobiPrefix

/-! # Localizing a sine comparison to any fixed positive grid fraction

A Fejér kernel of length L has central coefficient L. Outside the first
and last 1/H of the circle, the geometric sum gives a pointwise upper
bound H²/4, independently of L and of the denominator. -/

namespace PrimeFactors.OddPrefixFejerWindow

open Finset OddPrefixSineWave OddPrefixShiftKernel OddPrefixThirdSpectrum
open scoped ComplexConjugate
open private PrimeFactors.BoxSmoothedJacobiPrefix.half_chord
  from PrimeFactors.BoxSmoothedJacobiPrefix
open private PrimeFactors.OddPrefixSineDistance.wave PrimeFactors.OddPrefixSineDistance.add_wave
  PrimeFactors.OddPrefixSineDistance.extract from PrimeFactors.OddPrefixSineDistance
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery

abbrev endpoint (d H : ℕ) := d/H

/-- Even with integer rounding, the last actual character-sum cutoff is
at most floor(N/H). -/
theorem physical {d H : ℕ} (dp : 0<d) (hp : 0<H) (N : ℕ) :
    endpoint d H*N/d≤N/H := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  have h : ((endpoint d H*N/d)*H)*d≤N*d := by
    calc
      _ = ((endpoint d H*N/d)*d)*H := by ring
      _ ≤ (endpoint d H*N)*H := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = N*((d/H)*H) := by unfold endpoint; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  exact Nat.le_of_mul_le_mul_right h dp

private noncomputable abbrev w {d : ℕ} [NeZero d] (t k : ZMod d) := PrimeFactors.OddPrefixSineDistance.wave t k
private noncomputable def poly {d : ℕ} [NeZero d] (L : ℕ) (t : ZMod d) :=
  ∑ i∈range L,w t (2*(i:ZMod d))

noncomputable def weight {d : ℕ} [NeZero d] (L : ℕ) (t : ZMod d) : ℝ := ‖poly L t‖^2

noncomputable def smooth {d : ℕ} (L : ℕ) (C : ZMod d → ℤ) (k : ZMod d) : ℤ :=
  ∑ i∈range L,∑ j∈range L,C (k-2*((i:ZMod d)-j))

private theorem w_conj {d : ℕ} [NeZero d] (t k : ZMod d) : conj (w t k) = w t (-k) := by
  change conj (ZMod.stdAddChar (t*k))=ZMod.stdAddChar (t*(-k))
  rw [conjugate,mul_neg]

private theorem expansion {d : ℕ} [NeZero d] (L : ℕ) (t : ZMod d) :
    (weight L t:ℂ)=∑ i∈range L,∑ j∈range L,w t (2*((i:ZMod d)-j)) := by
  rw [weight,Complex.sq_norm,←Complex.mul_conj]
  unfold poly
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [w_conj,←PrimeFactors.OddPrefixSineDistance.add_wave]
  congr 2; ring

private theorem transfer {d : ℕ} [NeZero d] (L : ℕ) (f : ZMod d → ℂ) (C : ZMod d → ℤ)
    (base : ∀k,∑ t : ZMod d,f t*w t (-k)=(d:ℂ)*(C k:ℂ)) (k : ZMod d) :
    ∑ t : ZMod d,((weight L t:ℂ)*f t)*w t (-k)=(d:ℂ)*(smooth L C k:ℂ) := by
  have shift (t q : ZMod d) : w t (-(k-q))=w t q*w t (-k) := by
    rw [←PrimeFactors.OddPrefixSineDistance.add_wave]; congr 2; abel
  have row (t : ZMod d) : ((weight L t:ℂ)*f t)*w t (-k)=
      ∑ i∈range L,∑ j∈range L, f t*w t (-(k-2*((i:ZMod d)-j))) := by
    rw [expansion]
    simp_rw [sum_mul,shift]
    congr 1; funext i; congr 1; funext j; ring
  simp_rw [row]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=range L),base]
  simp only [smooth,Int.cast_sum,mul_sum]

private theorem first {d : ℕ} [NeZero d] (L : ℕ) (a b c e k : ZMod d) :
    ∑ t : ZMod d, ((weight L t:ℂ)*(16*(signal a b c e t:ℂ)))*w t (-k)=
      (d:ℂ)*(smooth L (coefficients a b c e) k:ℂ) :=
  transfer _ _ _ (PrimeFactors.OddPrefixSineDistance.extract a b c e) k

private theorem second {d : ℕ} [NeZero d] (L : ℕ) (a b c e : ZMod d) :
    ∑ t : ZMod d,(weight L t)^2*(16*signal a b c e t)=
      (d:ℝ)*(smooth L (smooth L (coefficients a b c e)) 0:ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have h:=transfer L _ _ (first L a b c e) 0
  simpa only [w,PrimeFactors.OddPrefixSineDistance.wave,neg_zero,mul_zero,
    AddChar.map_zero_eq_one,mul_one,pow_two,mul_assoc] using h

private theorem geometric {d : ℕ} [NeZero d] (L : ℕ) (t : ZMod d) :
    ‖ZMod.stdAddChar (2*t)-1‖*‖poly L t‖≤2 := by
  let z:=ZMod.stdAddChar (2*t)
  have bin (i : ℕ) : w t (2*(i:ZMod d))=z^i := by
    induction i with
    | zero => simp [w,PrimeFactors.OddPrefixSineDistance.wave]
    | succ i ih =>
      rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
      calc
        _ = w t (2*(i:ZMod d))*w t 2 := PrimeFactors.OddPrefixSineDistance.add_wave t _ _
        _ = _ := by rw [ih]; change _*ZMod.stdAddChar (t*2)=_*ZMod.stdAddChar (2*t); rw [mul_comm t]
  have z1 : ‖z‖=1:=by simp [z,ZMod.stdAddChar_apply]
  change ‖z-1‖*‖∑ i∈range L,w t (2*(i:ZMod d))‖≤2
  simp_rw [bin]
  rw [←norm_mul,mul_geom_sum]
  exact (norm_sub_le ..).trans (by rw [norm_pow,z1,one_pow,norm_one]; norm_num)

private theorem outside {d H L : ℕ} [NeZero d] (hp : 0<H) {t : ZMod d} (nz : 2*t≠0)
    (left : endpoint d H<(2*t).val) (right : endpoint d H<(-(2*t)).val) :
    4*weight L t≤(H:ℝ)^2 := by
  let j:=2*t
  haveI : NeZero j:=⟨nz⟩
  have v:=ZMod.val_neg_of_ne_zero j
  have lower (x : ZMod d) (late : endpoint d H<x.val) (half : 2*x.val≤d) :
      4≤(H:ℝ)*‖ZMod.stdAddChar x-1‖ := by
    have dpos : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
    have bound:=PrimeFactors.BoxSmoothedJacobiPrefix.half_chord x half
    have size : (d:ℝ)≤(H:ℝ)*x.val:=by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp late).le.trans_eq (Nat.mul_comm ..)
    have mult := mul_le_mul_of_nonneg_left ((div_le_iff₀ dpos).mp bound) (Nat.cast_nonneg H : (0:ℝ)≤H)
    apply le_of_mul_le_mul_right (a:=(d:ℝ)) _ dpos
    nlinarith only [size,mult]
  have gap : 4≤(H:ℝ)*‖ZMod.stdAddChar j-1‖ := by
    by_cases first : 2*j.val≤d
    · exact lower j left first
    · have h:=lower (-j) right (by have u:=j.val_lt; omega)
      rwa [←conjugate,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj] at h
  have geom:=geometric L t
  change ‖ZMod.stdAddChar j-1‖*‖poly L t‖≤2 at geom
  have gr:=mul_le_mul_of_nonneg_right gap (norm_nonneg (poly L t))
  have gh:=mul_le_mul_of_nonneg_left geom (Nat.cast_nonneg H : (0:ℝ)≤H)
  have base : 2*‖poly L t‖≤(H:ℝ):=by nlinarith only [gr,gh]
  simpa only [weight,mul_pow,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by positivity) base 2

private theorem square_bound {d H L : ℕ} [Fact d.Prime] (lo : Odd d) (hp : 0<H) (a b c e : (ZMod d)ˣ)
    (same : ∀j : ℕ, 0<j → j≤endpoint d H →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (t : ZMod d) :
    let f:=signal a.val b.val c.val e.val t
    (weight L t*(16*f))^2≤16*(weight L t)^2*(16*f)+32*(H:ℝ)^4 := by
  let f:=signal a.val b.val c.val e.val t
  change (weight L t*(16*f))^2≤16*(weight L t)^2*(16*f)+32*(H:ℝ)^4
  have unit := abs_le.mp (signal_le_one a.val b.val c.val e.val t)
  change -1≤f ∧ f≤1 at unit
  by_cases neg : f<0
  · have off:=(OddPrefixSineSites.negative_iff lo a b c e t).mp neg
    let j:=2*t
    have nz : j≠0:=by intro zero; simp [show 2*t=0 from zero,column] at off
    have missed {x : ZMod d} (nonzero : x≠0)
        (different : column a x+column b x≠column c x+column e x) : endpoint d H<x.val := by
      by_contra! h
      have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr nonzero)
      exact different (by simpa only [ZMod.natCast_zmod_val] using same x.val xp h)
    have back : column a (-j)+column b (-j)≠column c (-j)+column e (-j) := by
      simp only [PrimeFactors.OddPrimePrefixRecovery.opposite lo _ nz]
      intro same'
      apply off
      linear_combination same'
    have wt := outside (L:=L) hp nz (missed nz off) (missed (neg_ne_zero.mpr nz) back)
    have charge : f^2-f≤2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr unit.2) (show 0≤1+f by linarith),unit.1]
    have wt2:=pow_le_pow_left₀ (show 0≤4*weight L t by dsimp [weight]; positivity) wt 2
    nlinarith only [mul_le_mul_of_nonneg_left charge (sq_nonneg (weight L t)),wt2]
  · have low:=le_of_not_gt neg
    nlinarith only [mul_nonneg (sq_nonneg (weight L t)) (mul_nonneg low (sub_nonneg.mpr unit.2)),pow_nonneg (Nat.cast_nonneg H : (0:ℝ)≤H) 4]

/-- Any agreement throughout a reciprocal-fraction scan restricts the integer Fourier scores. -/
theorem obstruction {d H L : ℕ} [Fact d.Prime] (lo : Odd d) (hp : 0<H) (a b c e : (ZMod d)ˣ)
    (same : ∀j : ℕ, 0<j → j≤endpoint d H →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (k : ZMod d) :
    let C:=coefficients a.val b.val c.val e.val
    (smooth L C k)^2≤16*smooth L (smooth L C) 0+32*(H:ℤ)^4 := by
  let C:=coefficients a.val b.val c.val e.val
  let f (t : ZMod d):=16*signal a.val b.val c.val e.val t
  let G (t : ZMod d):=weight L t*f t
  have pos : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
  have cap : ∑ t : ZMod d,G t^2≤(d:ℝ)*(16*(smooth L (smooth L C) 0:ℝ)+32*(H:ℝ)^4) := by
    calc
      _ ≤ ∑ t : ZMod d,(16*((weight L t)^2*f t)+32*(H:ℝ)^4) := sum_le_sum (fun t _=>by
        simpa only [mul_assoc] using square_bound (L:=L) lo hp a b c e same t)
      _ = _ := by
        simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,f,second]
        dsimp only [C]
        ring
  have mag : (d:ℝ)*|(smooth L C k:ℝ)| ≤ ∑ t : ZMod d, |G t| := by
    calc
      _ = ‖(d:ℂ)*(smooth L C k:ℂ)‖ := by
        rw [norm_mul,show (smooth L C k:ℂ)=((smooth L C k:ℝ):ℂ) by norm_cast]
        simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
      _ = ‖∑ t : ZMod d, ((weight L t:ℂ)*(16*(signal a.val b.val c.val e.val t:ℂ)))*w t (-k)‖ :=
        congrArg norm (first L a.val b.val c.val e.val k).symm
      _ ≤ _ := (norm_sum_le ..).trans_eq (by
        apply sum_congr rfl
        intro t _
        have unit : ‖w t (-k)‖=1:=by simp [w,PrimeFactors.OddPrefixSineDistance.wave,ZMod.stdAddChar_apply]
        rw [norm_mul,unit,mul_one]
        change _=|weight L t*(16*signal a.val b.val c.val e.val t)|
        rw [←Complex.ofReal_ofNat (n:=16),←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs])
  have cs : (∑t : ZMod d, |G t|)^2 ≤ (d:ℝ)*∑t : ZMod d,G t^2 := by
    simpa only [card_univ,ZMod.card,sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun t : ZMod d=>|G t|))
  have square := pow_le_pow_left₀ (mul_nonneg pos.le (abs_nonneg _)) mag 2
  have chain:=square.trans (cs.trans (mul_le_mul_of_nonneg_left cap pos.le))
  rw [mul_pow,sq_abs,←mul_assoc,←pow_two] at chain
  exact_mod_cast (le_of_mul_le_mul_left chain (pow_pos pos 2))

end PrimeFactors.OddPrefixFejerWindow
