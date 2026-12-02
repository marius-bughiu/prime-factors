import PrimeFactors.OddPrefixFejerTailMass
import PrimeFactors.OddGridSpectralReading

/-! # The two-sine signal on an observed arc

A Fejér weight has nonnegative Fourier coefficients. The sine-square
product has weighted mean at least dL/4 whenever neither true ending is
within L−1 of zero. Coincident or opposite endings cause no exception. -/

namespace PrimeFactors.OddGridWindowedSineMass

open Finset OddPrefixFejerWindow OddPrefixFejerResonance OddPrefixSineWave
open private PrimeFactors.OddPrefixFejerWindow.w PrimeFactors.OddPrefixFejerWindow.poly
  PrimeFactors.OddPrefixFejerWindow.transfer from PrimeFactors.OddPrefixFejerWindow
open private PrimeFactors.OddPrefixSineDistance.wave PrimeFactors.OddPrefixSineDistance.add_wave from PrimeFactors.OddPrefixSineDistance
open private PrimeFactors.OddGridSpectralReading.C PrimeFactors.OddGridSpectralReading.cos_sum
  PrimeFactors.OddGridSpectralReading.cos_sub PrimeFactors.OddGridSpectralReading.cos_double
  from PrimeFactors.OddGridSpectralReading

variable {d : ℕ} [NeZero d]

noncomputable abbrev cosMode (x : ZMod d) : ℝ := PrimeFactors.OddGridSpectralReading.C x
private noncomputable def spike (k : ZMod d) : ℤ := if k=0 then 1 else 0
private noncomputable def count (L : ℕ) (k : ZMod d) := smooth L spike k

private theorem cos_total (L : ℕ) (k : ZMod d) :
    ∑t : ZMod d,weight L t*cosMode (t*k)=(d:ℝ)*(count L k:ℝ) := by
  let wave:=PrimeFactors.OddPrefixFejerWindow.w (d:=d)
  have base (z : ZMod d) : ∑t : ZMod d,(1:ℂ)*wave t (-z)=(d:ℂ)*(spike z:ℂ) := by
    simp only [one_mul,wave,PrimeFactors.OddPrefixFejerWindow.w,PrimeFactors.OddPrefixSineDistance.wave,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),ZMod.card,neg_eq_zero,spike,Int.cast_ite,
      Int.cast_one,Int.cast_zero,mul_ite,mul_one,mul_zero,Nat.cast_ite,Nat.cast_zero]
  have h:=congrArg Complex.re (PrimeFactors.OddPrefixFejerWindow.transfer L _ _ base k)
  simpa only [mul_one,Complex.re_sum,Complex.ofReal_re,Complex.ofReal_im,PrimeFactors.OddPrefixFejerWindow.w,
    PrimeFactors.OddPrefixSineDistance.wave,mul_neg,←conjugate,Complex.conj_re,
    Complex.mul_re,Complex.natCast_re,Complex.intCast_re,Complex.natCast_im,zero_mul,sub_zero,
    cosMode,PrimeFactors.OddGridSpectralReading.C,count] using h

omit [NeZero d] in
private theorem nn (L : ℕ) (k : ZMod d) : 0≤count L k := by
  unfold count smooth
  apply sum_nonneg; intro i _; apply sum_nonneg; intro j _; dsimp only [spike]; split <;> decide

omit [NeZero d] in
private theorem at_zero (lo : Odd d) {L : ℕ} (size : L≤d) : count L (0:ZMod d)=L := by
  have two : IsUnit (2:ZMod d):=(ZMod.isUnit_iff_coprime 2 d).mpr lo.coprime_two_left
  have eq {i j : ℕ} (hi : i<L) (hj : j<L) :
      0-2*((i:ZMod d)-j)=0 ↔ j=i := by
    rw [zero_sub,neg_eq_zero,two.mul_right_eq_zero,sub_eq_zero]
    constructor
    · intro h
      have e:=congrArg ZMod.val h
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (hi.trans_le size),Nat.mod_eq_of_lt (hj.trans_le size),eq_comm] using e
    · rintro rfl; rfl
  change (∑i∈range L,∑j∈range L,spike (0-2*((i:ZMod d)-(j:ZMod d))))=L
  calc
    _ = ∑i∈range L,∑j∈range L,(if j=i then (1:ℤ) else 0) := by
      apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
      simp only [spike,eq (mem_range.mp hi) (mem_range.mp hj)]
    _ = ∑ _i∈range L,(1:ℤ) := by
      apply sum_congr rfl; intro i hi; simp [hi]
    _ = _ := by simp

omit [NeZero d] in
private theorem off (lo : Odd d) {L : ℕ} {a : ZMod d} (away : a∉offsets d (L-1)) :
    count L (2*a)=0 := by
  have two : IsUnit (2:ZMod d):=(ZMod.isUnit_iff_coprime 2 d).mpr lo.coprime_two_left
  unfold count smooth
  apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj
  apply if_neg
  intro match'
  have eq : a=(i:ZMod d)-j := two.mul_left_cancel (sub_eq_zero.mp match')
  have il:=mem_range.mp hi
  have jl:=mem_range.mp hj
  exact away (mem_image.mpr ⟨(i:ℤ)-j,mem_Icc.mpr ⟨by omega,by omega⟩,by push_cast; exact eq.symm⟩)

theorem weight_sum (lo : Odd d) {L : ℕ} (size : L≤d) :
    ∑t : ZMod d,weight L t=(d:ℝ)*L := by
  have h:=cos_total L (0:ZMod d)
  simpa only [mul_zero,cosMode,PrimeFactors.OddGridSpectralReading.C,AddChar.map_zero_eq_one,
    Complex.one_re,mul_one,at_zero lo size,Int.cast_natCast] using h

theorem weight_cap (L : ℕ) (t : ZMod d) : weight L t ≤ (L:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le ..).trans
  simp [PrimeFactors.OddPrefixFejerWindow.w,PrimeFactors.OddPrefixSineDistance.wave,ZMod.stdAddChar_apply]

/-- The nonzero-site weight needs a single geometric quotient; it need not
be evaluated by adding L terms at every point. -/
theorem geometric_weight (L : ℕ) (t : ZMod d) (nz : 2*t≠0) :
    let z:=ZMod.stdAddChar (2*t)
    weight L t=‖z^L-1‖^2/‖z-1‖^2 := by
  let z:=ZMod.stdAddChar (2*t)
  have bin (i : ℕ) : PrimeFactors.OddPrefixFejerWindow.w t (2*(i:ZMod d))=z^i := by
    induction i with
    | zero => simp [PrimeFactors.OddPrefixFejerWindow.w,PrimeFactors.OddPrefixSineDistance.wave]
    | succ i ih =>
      rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
      calc
        _ = PrimeFactors.OddPrefixFejerWindow.w t (2*(i:ZMod d))*PrimeFactors.OddPrefixFejerWindow.w t 2 := PrimeFactors.OddPrefixSineDistance.add_wave t _ _
        _ = _ := by rw [ih]; change _*ZMod.stdAddChar (t*2)=_*ZMod.stdAddChar (2*t); rw [mul_comm t]
  have neq : z≠1:=by
    intro eq
    apply nz
    apply ZMod.injective_stdAddChar
    simpa only [AddChar.map_zero_eq_one] using eq
  have diff : z-1≠0:=sub_ne_zero.mpr neq
  have geom : (z-1)*PrimeFactors.OddPrefixFejerWindow.poly L t=z^L-1 := by
    dsimp only [PrimeFactors.OddPrefixFejerWindow.poly]
    simp_rw [bin]; exact mul_geom_sum ..
  have norms:=congrArg norm geom
  rw [norm_mul] at norms
  apply (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr diff))).mpr
  change ‖PrimeFactors.OddPrefixFejerWindow.poly L t‖^2*‖z-1‖^2=‖z^L-1‖^2
  rw [←mul_pow,mul_comm,norms]

/-- At most the two individual near-zero frequencies need special handling. -/
theorem square_mass (lo : Odd d) {L : ℕ} (size : L≤d) (a b : ZMod d)
    (an : a∉offsets d (L-1)) (bn : b∉offsets d (L-1)) :
    (d:ℝ)*L ≤ 4*∑t : ZMod d,weight L t*(sine (t*a)*sine (t*b))^2 := by
  have cross (u v : ZMod d) : 0≤∑t : ZMod d,weight L t*(cosMode (t*u)*cosMode (t*v)) := by
    have eq : 2*(∑t : ZMod d,weight L t*(cosMode (t*u)*cosMode (t*v))) =
        (∑t : ZMod d,weight L t*cosMode (t*(u+v)))+(∑t : ZMod d,weight L t*cosMode (t*(u-v))) := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro t _
      simp only [mul_add,mul_sub,cosMode,PrimeFactors.OddGridSpectralReading.cos_sum,
        PrimeFactors.OddGridSpectralReading.cos_sub]; ring
    simp only [cos_total] at eq
    have pos (k : ZMod d) : (0:ℝ)≤count L k:=by exact_mod_cast nn L k
    linarith only [eq,mul_nonneg (Nat.cast_nonneg d) (pos (u+v)),mul_nonneg (Nat.cast_nonneg d) (pos (u-v))]
  have row (t : ZMod d) : 4*(weight L t*(sine (t*a)*sine (t*b))^2)=
      weight L t-weight L t*cosMode (t*(2*a))-weight L t*cosMode (t*(2*b))+
      weight L t*(cosMode (t*(2*a))*cosMode (t*(2*b))) := by
    simp only [show ∀x : ZMod d,t*(2*x)=2*(t*x) from fun _=>by ring,cosMode,
      PrimeFactors.OddGridSpectralReading.cos_double]
    ring
  rw [mul_sum]; simp_rw [row]
  simp only [sum_add_distrib,sum_sub_distrib,weight_sum lo size,cos_total,off lo an,off lo bn,Int.cast_zero,mul_zero,sub_zero]
  linarith only [cross (2*a) (2*b)]

end PrimeFactors.OddGridWindowedSineMass
