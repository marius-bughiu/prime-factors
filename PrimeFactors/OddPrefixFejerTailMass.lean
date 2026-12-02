import PrimeFactors.OddPrefixFejerResonance

/-! # The finite Fejér mass outside the observed interval

A pointwise geometric bound and a telescoping majorant give total omitted
mass at most d²/(2J), J=floor(d/H)>0. This estimate uses counting measure
on the residue grid and includes the last pair of sites before its midpoint. -/

namespace PrimeFactors.OddPrefixFejerTailMass

open Finset OddPrefixSineWave OddPrefixFejerWindow
open private PrimeFactors.BoxSmoothedJacobiPrefix.half_chord from PrimeFactors.BoxSmoothedJacobiPrefix
open private PrimeFactors.OddPrefixFejerWindow.geometric PrimeFactors.OddPrefixFejerWindow.poly
  from PrimeFactors.OddPrefixFejerWindow

private noncomputable def cap (J k : ℕ) : ℝ := ((max J (k-1):ℕ):ℝ)⁻¹
private noncomputable def step (J k : ℕ) := cap J k-cap J (k+1)

private theorem step_nonneg {J : ℕ} (jp : 0<J) (k : ℕ) : 0≤step J k := by
  apply sub_nonneg.mpr
  apply inv_anti₀ (by exact_mod_cast lt_of_lt_of_le jp (Nat.le_max_left ..))
  exact_mod_cast max_le_max_left J (by omega : k-1≤k+1-1)

private theorem total {d J : ℕ} [NeZero d] (jp : 0<J) : ∑x : ZMod d,step J x.val ≤ (J:ℝ)⁻¹ := by
  have rep (i : Fin d) : (ZMod.finEquiv d i).val = i.val := by
    have e : ZMod.finEquiv d i=(i.val:ZMod d) := by
      rw [←map_natCast (ZMod.finEquiv d) i.val]; congr; exact (Fin.cast_val_eq_self i).symm
    rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  have sums (n : ℕ) : ∑k∈range n,step J k=cap J 0-cap J n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,step]; ring
  calc
    _ = ∑i : Fin d,step J (ZMod.finEquiv d i).val :=
      (Equiv.sum_comp (ZMod.finEquiv d).toEquiv _).symm
    _ = ∑k∈range d,step J k := by simp_rw [rep]; exact Fin.sum_univ_eq_sum_range ..
    _ = cap J 0-cap J d := sums _
    _ ≤ _ := by
      have nn : 0≤cap J d:=by dsimp [cap]; positivity
      simpa only [cap,Nat.zero_sub,Nat.max_zero] using sub_le_self (cap J 0) nn

private theorem telescopes {x : ℝ} (h : 1<x) : (x^2)⁻¹≤(x-1)⁻¹-x⁻¹ := by
  have p := sub_pos.mpr h
  have xp : 0<x := by linarith
  field_simp [p.ne',xp.ne']
  exact one_div_le_one_div_of_le (mul_pos p xp) (by nlinarith only [xp])

private theorem close_bound {d L J : ℕ} [NeZero d] (jp : 0<J) (t x : ZMod d)
    (chord : ‖ZMod.stdAddChar x-1‖=‖ZMod.stdAddChar (2*t)-1‖)
    (late : J<x.val) (half : 2*x.val≤d) :
    weight L t ≤ ((d:ℝ)^2/4)*step J x.val := by
  have dp : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
  have xp : 0<(x.val:ℝ):=by exact_mod_cast jp.trans late
  have low:=(div_le_iff₀ dp).mp (PrimeFactors.BoxSmoothedJacobiPrefix.half_chord x half)
  rw [chord] at low
  have gr:=PrimeFactors.OddPrefixFejerWindow.geometric L t
  have xg:=mul_le_mul_of_nonneg_right low (norm_nonneg (PrimeFactors.OddPrefixFejerWindow.poly L t))
  have dg:=mul_le_mul_of_nonneg_left gr dp.le
  have raw : (2*(x.val:ℝ))*‖PrimeFactors.OddPrefixFejerWindow.poly L t‖≤d:=by nlinarith only [xg,dg]
  have sqr:=pow_le_pow_left₀ (by positivity : 0≤(2*(x.val:ℝ))*‖PrimeFactors.OddPrefixFejerWindow.poly L t‖) raw 2
  have val : weight L t≤((d:ℝ)^2/4)/((x.val:ℝ)^2) := by
    apply (le_div_iff₀ (sq_pos_of_pos xp)).mpr
    change ‖PrimeFactors.OddPrefixFejerWindow.poly L t‖^2 * _≤_
    nlinarith only [sqr]
  have it : ((x.val:ℝ)^2)⁻¹≤step J x.val := by
    have jp1 : J≤x.val-1:=by omega
    have x1 : (1:ℝ)<x.val:=by exact_mod_cast (show 1<x.val by omega)
    simp only [step,cap,Nat.max_eq_right jp1,Nat.add_sub_cancel,Nat.max_eq_right late.le,
      Nat.cast_sub (show 1≤x.val by omega),Nat.cast_one]
    exact telescopes x1
  exact val.trans (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left it (by positivity : 0≤(d:ℝ)^2/4))

/-- The nonnegative majorant charges both representatives of a reflected
site so its full sum is an explicit telescope. -/
noncomputable def major {d : ℕ} [NeZero d] (J : ℕ) (t : ZMod d) : ℝ :=
  (d:ℝ)^2/4*(step J (2*t).val+step J (-(2*t)).val)

theorem major_nonneg {d J : ℕ} [NeZero d] (jp : 0<J) (t : ZMod d) : 0≤major J t :=
  mul_nonneg (by positivity) (add_nonneg (step_nonneg jp _) (step_nonneg jp _))

theorem outside {d J L : ℕ} [NeZero d] (jp : 0<J) (t : ZMod d)
    (late : J<(2*t).val) (back : J<(-(2*t)).val) : weight L t≤major J t := by
  let x:=2*t
  have nz : x≠0:=by intro z; change J<x.val at late; simp only [z,ZMod.val_zero,not_lt_zero'] at late
  haveI : NeZero x:=⟨nz⟩
  have neg:=ZMod.val_neg_of_ne_zero x
  by_cases half : 2*x.val≤d
  · have one:=close_bound (L:=L) jp t x rfl late half
    exact one.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (step_nonneg jp _)) (by positivity))
  · have chord : ‖ZMod.stdAddChar (-x)-1‖=‖ZMod.stdAddChar (2*t)-1‖ := by
      rw [←conjugate,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj]
      simp only [map_one]; rfl
    have one:=close_bound (L:=L) jp t (-x) chord back (by omega)
    exact one.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (step_nonneg jp _)) (by positivity))

theorem total_major {d J : ℕ} [NeZero d] (lo : Odd d) (jp : 0<J) :
    ∑t : ZMod d,major J t ≤ (d:ℝ)^2/2*(J:ℝ)⁻¹ := by
  obtain ⟨u,eu⟩:=(ZMod.isUnit_iff_coprime 2 d).mpr lo.coprime_two_left
  let e:=u.mulLeft
  have eq (t : ZMod d) : e t=2*t := by change u.val*t=_; rw [eu]; norm_num
  have shift (f : ZMod d→ℝ) : ∑t : ZMod d,f (2*t)=∑t : ZMod d,f t:=by simpa only [eq] using Equiv.sum_comp e f
  have mirror := Equiv.sum_comp (Equiv.neg (ZMod d)) (fun t : ZMod d=>step J t.val)
  change ∑t : ZMod d,step J (-t).val=∑t : ZMod d,step J t.val at mirror
  simp only [major,←mul_sum,sum_add_distrib,shift (fun t=>step J t.val),shift (fun t=>step J (-t).val),mirror]
  have bound:=mul_le_mul_of_nonneg_left (total (d:=d) jp) (by positivity : (0:ℝ)≤d^2)
  nlinarith only [bound]

end PrimeFactors.OddPrefixFejerTailMass
