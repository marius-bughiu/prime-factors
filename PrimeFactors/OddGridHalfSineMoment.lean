import PrimeFactors.OddPrefixSineSites
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

/-! Exact sine sums over the first half of a finite odd grid and a uniform
rational lower bound on each of its first thirteen odd harmonics. -/
namespace PrimeFactors.OddGridHalfSineMoment

open Finset OddPrefixSineWave

private theorem at_nat {d : ℕ} [NeZero d] (n : ℕ) :
    sine (n:ZMod d)=Real.sin (2*Real.pi*n/d) := by
  have e := ZMod.stdAddChar_coe (N:=d) (n:ℤ)
  rw [Int.cast_natCast] at e
  have h : ZMod.stdAddChar (n:ZMod d)=Complex.exp (((2*Real.pi*n/d:ℝ):ℂ)*Complex.I) := by
    rw [e]; push_cast; congr 1; ring
  simp only [sine,h,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,
    Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]

private theorem telescope (x : ℝ) (H : ℕ) :
    2*Real.sin x*(∑j∈range H,Real.sin (2*((j:ℝ)+1)*x))=
      Real.cos x-Real.cos ((2*(H:ℝ)+1)*x) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have step := Real.two_mul_sin_mul_sin (2*((H:ℝ)+1)*x) x
    rw [show 2*((H:ℝ)+1)*x-x=(2*(H:ℝ)+1)*x by ring,
      show 2*((H:ℝ)+1)*x+x=(2*((H:ℝ)+1)+1)*x by ring] at step
    linarith only [step]

/-- An odd harmonic's doubled half-grid sine sum is an explicit cotangent. -/
theorem half_sum {d m : ℕ} [NeZero d] (od : Odd d) (om : Odd m) (small : m<d) :
    2*(∑j∈range (d/2),sine ((m:ZMod d)*((j:ZMod d)+1)))=
      Real.cos (Real.pi*m/(2*d))/Real.sin (Real.pi*m/(2*d)) := by
  let x := Real.pi*m/(2*d)
  have dp : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have mp : 0<m := by rcases om with ⟨k,hk⟩; omega
  have sm : (m:ℝ)<d := by exact_mod_cast small
  have xp : 0<x := by dsimp [x]; positivity
  have xl : x<Real.pi/2 := by
    dsimp [x]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_lt_mul_of_pos_left sm Real.pi_pos]
  have sn := Real.sin_pos_of_pos_of_lt_pi xp (by linarith only [xl,Real.pi_pos])
  have cs := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith only [xp,Real.pi_pos],xl⟩
  have angle (j : ℕ) : sine ((m:ZMod d)*((j:ZMod d)+1))=Real.sin (2*((j:ℝ)+1)*(2*x)) := by
    rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_mul,at_nat]
    push_cast; dsimp [x]; congr 1; ring
  simp only [angle]
  have id := telescope (2*x) (d/2)
  have hh : 2*(d/2)+1=d := by have := Nat.odd_iff.mp od; omega
  have hh' : 2*((d/2:ℕ):ℝ)+1=d := by exact_mod_cast hh
  have endp : (2*((d/2:ℕ):ℝ)+1)*(2*x)=(m:ℝ)*Real.pi := by rw [hh']; dsimp [x]; field_simp; ring
  have last : Real.cos ((m:ℝ)*Real.pi) = -1 := by
    simpa only [sub_zero,Real.cos_zero,mul_one,om.neg_one_pow] using Real.cos_nat_mul_pi_sub 0 m
  rw [endp,last,Real.sin_two_mul,Real.cos_two_mul] at id
  apply (eq_div_iff sn.ne').mpr
  apply (mul_left_cancel₀ cs.ne' (M₀:=ℝ))
  linarith only [id]

/-- Rationalized cotangent lower bound, uniform at widths above fifty. -/
theorem lower {d m : ℕ} [NeZero d] (od : Odd d) (wide : 50<d) (om : Odd m) (small : m≤25) :
    (d:ℝ)*((7/11:ℝ)/m-(11/14:ℝ)*m/51^2) ≤
      2*(∑j∈range (d/2),sine ((m:ZMod d)*((j:ZMod d)+1))) := by
  rw [half_sum od om (by omega)]
  let x := Real.pi*m/(2*d)
  have mp : 0<m := by rcases om with ⟨k,hk⟩; omega
  have dp : (0:ℝ)<d := by positivity
  have mp' : (0:ℝ)<m := by exact_mod_cast mp
  have lo : (51:ℝ)≤d := by exact_mod_cast wide
  have hi : (m:ℝ)≤25 := by exact_mod_cast small
  have pi : Real.pi≤22/7 := by linarith only [Real.pi_lt_d4]
  have xpos : 0<x := by dsimp [x]; positivity
  have xu : x ≤ (11/7:ℝ)*m/d := by
    dsimp [x]; rw [div_le_div_iff₀ (by positivity) dp]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi mp'.le) dp.le]
  have xu1 : x<1 := by apply lt_of_le_of_lt xu; rw [div_lt_iff₀ dp]; linarith
  have sn := Real.sin_pos_of_pos_of_lt_pi xpos (by linarith only [xu1,Real.pi_gt_three])
  have cs := Real.cos_nonneg_of_mem_Icc (x:=x) ⟨by linarith only [xpos,Real.pi_pos],by linarith only [xu1,Real.pi_gt_three]⟩
  have cot_l : 1/x-x/2 ≤ Real.cos x/Real.sin x := by
    calc 1/x-x/2 = (1-x^2/2)/x := by field_simp; ring
         _ ≤ Real.cos x/x := div_le_div_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x)) xpos.le
         _ ≤ _ := div_le_div_of_nonneg_left cs sn (Real.sin_le xpos.le)
  change _ ≤ Real.cos x/Real.sin x
  apply le_trans _ cot_l
  have inv : d*((7/11:ℝ)/m)≤1/x := by
    rw [le_div_iff₀ xpos]
    have bound := mul_le_mul_of_nonneg_left xu (by positivity : 0≤(d:ℝ)*((7/11:ℝ)/m))
    calc _ ≤ _ := bound
         _ = 1 := by field_simp; ring
  have correction : x/2 ≤ d*((11/14:ℝ)*m/51^2) := by
    apply le_trans (div_le_div_of_nonneg_right xu (by norm_num))
    rw [div_div,div_le_iff₀ (by positivity)]
    have dsq : (51:ℝ)^2≤(d:ℝ)^2 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_right dsq mp'.le]
  linarith only [inv,correction]

end PrimeFactors.OddGridHalfSineMoment
