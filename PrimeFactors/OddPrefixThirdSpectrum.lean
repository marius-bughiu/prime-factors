import PrimeFactors.OddPrefixThirdWindow
import PrimeFactors.OddPrefixSineDistance
import Mathlib.Algebra.Order.Chebyshev

/-! # A spectral sufficient test for the first-third prefix bound

All scores are integer counts of the sixteen signed frequencies of four
supplied endings. Failure to separate restricts those counts in every
frequency window. -/

namespace PrimeFactors.OddPrefixThirdSpectrum

open Finset OddPrefixSineWave OddPrefixThirdWindow OddPrefixShiftKernel ThirdGridFlatProfiles
open private PrimeFactors.OddPrefixSineDistance.wave PrimeFactors.OddPrefixSineDistance.coefficient
  PrimeFactors.OddPrefixSineDistance.add_wave PrimeFactors.OddPrefixSineDistance.extract
  from PrimeFactors.OddPrefixSineDistance

/-- The coefficient of 16 times the four-sine product. Each of the sixteen
sign choices contributes plus or minus one at its signed sum. -/
noncomputable abbrev coefficients {d : ℕ} (a b c e : ZMod d) : ZMod d → ℤ :=
  PrimeFactors.OddPrefixSineDistance.coefficient a b c e

/-- One multiplication by the first-third window in Fourier coordinates. -/
noncomputable def mix {d : ℕ} (C : ZMod d → ℤ) (k : ZMod d) :=
  33*C k + 24*(C (k-2)+C (k+2)) + 8*(C (k-4)+C (k+4))

private noncomputable abbrev wave {d : ℕ} [NeZero d] (t k : ZMod d) :=
  PrimeFactors.OddPrefixSineDistance.wave t k

private theorem fourier_window {d : ℕ} [NeZero d] (t : ZMod d) :
    (window t:ℂ)=33+24*(wave t 2+wave t (-2))+8*(wave t 4+wave t (-4)) := by
  let z:=wave t 2
  let v:=wave t (-2)
  have st : 2*((ZMod.stdAddChar (2*t)).re:ℂ)=z+v := by
    have e : v=star (ZMod.stdAddChar (2*t)) := by
      change ZMod.stdAddChar (t*(-2))=star (ZMod.stdAddChar (2*t))
      rw [mul_neg, mul_comm t,←conjugate]; rfl
    change _=ZMod.stdAddChar (t*2)+v
    rw [e,mul_comm t]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  have inv : z*v=1 := by
    change wave t 2*wave t (-2)=1
    rw [←PrimeFactors.OddPrefixSineDistance.add_wave,add_neg_cancel]
    simp [wave,PrimeFactors.OddPrefixSineDistance.wave]
  have zsq : wave t 4=z*z := by convert PrimeFactors.OddPrefixSineDistance.add_wave t (2:ZMod d) 2 using 2; norm_num
  have vsq : wave t (-4)=v*v := by convert PrimeFactors.OddPrefixSineDistance.add_wave t (-2:ZMod d) (-2) using 2; ring
  rw [zsq,vsq]
  change ((2*(3+4*(ZMod.stdAddChar (2*t)).re)^2-1:ℝ):ℂ)=33+24*(z+v)+8*(z*z+v*v)
  push_cast
  rw [show (4:ℂ)*((ZMod.stdAddChar (2*t)).re:ℂ)=2*(z+v) by linear_combination 2*st]
  linear_combination 16*inv

private theorem transfer {d : ℕ} [NeZero d] (f : ZMod d → ℂ) (C : ZMod d → ℤ)
    (base : ∀k,∑ t : ZMod d,f t*wave t (-k)=(d:ℂ)*(C k:ℂ)) (k : ZMod d) :
    ∑ t : ZMod d,((window t:ℂ)*f t)*wave t (-k)=(d:ℂ)*(mix C k:ℂ) := by
  have shifted (t q : ZMod d) : wave t (-(k-q))=wave t q*wave t (-k) := by
    rw [←PrimeFactors.OddPrefixSineDistance.add_wave]; congr 2; abel
  have back (t q : ZMod d) : wave t (-(k+q))=wave t (-q)*wave t (-k) := by
    rw [←PrimeFactors.OddPrefixSineDistance.add_wave]; congr 2; abel
  have row (t : ZMod d) : ((window t:ℂ)*f t)*wave t (-k)=
      33*(f t*wave t (-k))+
      24*(f t*wave t (-(k-2))+f t*wave t (-(k+2)))+
      8*(f t*wave t (-(k-4))+f t*wave t (-(k+4))) := by
    rw [fourier_window,shifted,back,shifted,back]; ring
  simp_rw [row,mul_add,sum_add_distrib,←mul_sum,base]
  push_cast [mix]
  ring

private theorem first {d : ℕ} [NeZero d] (a b c e k : ZMod d) :
    ∑ t : ZMod d, ((window t:ℂ)*(16*(signal a b c e t:ℂ)))*wave t (-k)=
      (d:ℂ)*(mix (coefficients a b c e) k:ℂ) :=
  transfer _ _ (PrimeFactors.OddPrefixSineDistance.extract a b c e) k

private theorem second {d : ℕ} [NeZero d] (a b c e : ZMod d) :
    ∑ t : ZMod d,(window t)^2*(16*signal a b c e t)=
      (d:ℝ)*(mix (mix (coefficients a b c e)) 0:ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have h:=transfer _ _ (first a b c e) 0
  simpa only [wave,PrimeFactors.OddPrefixSineDistance.wave,neg_zero,mul_zero,
    AddChar.map_zero_eq_one,mul_one,pow_two,mul_assoc] using h

/-- A necessary integer inequality if every site through the first third
agrees. It applies at each chosen Fourier index k. -/
theorem obstruction {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b c e : (ZMod d)ˣ)
    (same : ∀j : ℕ, 0<j → j≤cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (k : ZMod d) :
    let C:=coefficients a.val b.val c.val e.val
    (mix C k)^2≤16*mix (mix C) 0+512 := by
  let C:=coefficients a.val b.val c.val e.val
  let f (t : ZMod d):=16*signal a.val b.val c.val e.val t
  let G (t : ZMod d):=window t*f t
  have pos : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
  have cap : ∑ t : ZMod d,G t^2≤(d:ℝ)*(16*(mix (mix C) 0:ℝ)+512) := by
    calc
      _ ≤ ∑ t : ZMod d,(16*((window t)^2*f t)+512) := sum_le_sum (fun t _=>by
        simpa only [mul_assoc] using square_bound lo a b c e same t)
      _ = _ := by
        simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,f,second]
        change 16*((d:ℝ)*(mix (mix C) 0:ℝ))+(d:ℝ)*512=_
        ring
  have mag : (d:ℝ)*|(mix C k:ℝ)| ≤ ∑ t : ZMod d, |G t| := by
    calc
      _ = ‖(d:ℂ)*(mix C k:ℂ)‖ := by
        rw [norm_mul,show (mix C k:ℂ)=((mix C k:ℝ):ℂ) by norm_cast]
        simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
      _ = ‖∑ t : ZMod d, ((window t:ℂ)*(16*(signal a.val b.val c.val e.val t:ℂ)))*wave t (-k)‖ :=
        congrArg norm (first a.val b.val c.val e.val k).symm
      _ ≤ _ := (norm_sum_le ..).trans_eq (by
        apply sum_congr rfl
        intro t _
        have unit : ‖wave t (-k)‖=1:=by simp [wave,PrimeFactors.OddPrefixSineDistance.wave,ZMod.stdAddChar_apply]
        rw [norm_mul,unit,mul_one]
        change _=|window t*(16*signal a.val b.val c.val e.val t)|
        rw [←Complex.ofReal_ofNat (n:=16),←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs])
  have cs : (∑t : ZMod d, |G t|)^2 ≤ (d:ℝ)*∑t : ZMod d,G t^2 := by
    simpa only [card_univ,ZMod.card,sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun t : ZMod d=>|G t|))
  have square := pow_le_pow_left₀ (mul_nonneg pos.le (abs_nonneg _)) mag 2
  have chain:=square.trans (cs.trans (mul_le_mul_of_nonneg_left cap pos.le))
  rw [mul_pow,sq_abs,←mul_assoc,←pow_two] at chain
  exact_mod_cast (le_of_mul_le_mul_left chain (pow_pos pos 2))

/-- The arithmetic score is sufficient, including cases with low-frequency
resonances of either sign. No assumption on the product is needed. -/
theorem detect {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b c e : (ZMod d)ˣ) (k : ZMod d)
    (score : let C:=coefficients a.val b.val c.val e.val
      16*mix (mix C) 0+512<(mix C k)^2) :
    ∃ j : ℕ, 0<j ∧ j≤cutoff d ∧
      column a (j:ZMod d)+column b (j:ZMod d)≠column c (j:ZMod d)+column e (j:ZMod d) := by
  by_contra! same
  exact (not_lt_of_ge (obstruction lo a b c e same k)) score

/-- The second window has the nine coefficients of the doubled-site
frequencies 0, ±2, ±4, ±6 and ±8. -/
theorem twice_zero {d : ℕ} (C : ZMod d → ℤ) :
    mix (mix C) 0=2369*C 0+1968*(C 2+C (-2))+1104*(C 4+C (-4))+
      384*(C 6+C (-6))+64*(C 8+C (-8)) := by
  unfold mix
  ring_nf

/-- A nonzero isolated coefficient at k and a nonpositive weighted mean
already give a witness in the first third. Other frequencies may collide. -/
theorem isolated {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b c e : (ZMod d)ˣ) (k : ZMod d)
    (low : let C:=coefficients a.val b.val c.val e.val
      C 0≤0 ∧ C 2≤0 ∧ C (-2)≤0 ∧ C 4≤0 ∧ C (-4)≤0 ∧ C 6≤0 ∧ C (-6)≤0 ∧ C 8≤0 ∧ C (-8)≤0)
    (sep : let C:=coefficients a.val b.val c.val e.val
      C k≠0 ∧ C (k-2)=0 ∧ C (k+2)=0 ∧ C (k-4)=0 ∧ C (k+4)=0) :
    ∃ j : ℕ, 0<j ∧ j≤cutoff d ∧
      column a (j:ZMod d)+column b (j:ZMod d)≠column c (j:ZMod d)+column e (j:ZMod d) := by
  let C:=coefficients a.val b.val c.val e.val
  obtain ⟨h0,l2,r2,l4,r4,l6,r6,l8,r8⟩:=low
  obtain ⟨nz,p,q,r,s⟩:=sep
  have B : mix (mix C) 0≤0:=by rw [twice_zero]; dsimp only [C]; omega
  have val : mix C k=33*C k := by unfold mix; dsimp only [C]; rw [p,q,r,s]; ring
  apply detect lo a b c e k
  change 16*mix (mix C) 0+512<(mix C k)^2
  rw [val]
  have mag : 1≤(C k)^2 := by
    rcases lt_or_gt_of_ne nz with h|h
    · have h' : C k≤ -1:=by dsimp only [C]; omega
      nlinarith only [mul_nonneg (show 0≤ -1-C k by linarith) (show 0≤ -1-C k by linarith),h']
    · have h' : 1≤C k:=by dsimp only [C]; omega
      nlinarith only [sq_nonneg (C k-1),h']
  nlinarith only [B,mag]

private def pairBit (a b j : ℕ) := ((j*a%1009)+(j*b%1009))%2

/-- A product-matched nonflat comparison at denominator 1009. Integer
Fourier scores certify an early difference, first observed at site 22. -/
theorem control :
    3*673%2018=1 ∧ 1055*1689%2018=1 ∧
    (let C:=coefficients (3:ZMod 1009) 673 46 680; mix C 36=33 ∧ mix (mix C) 0=0) ∧
    (∀j : Fin 22,pairBit 3 673 j.val=pairBit 46 680 j.val) ∧
    pairBit 3 673 22≠pairBit 46 680 22 := by decide +kernel

/-- Prime realizations of the nonconstant rows in the width-1009 control.
The first 21 inclusive readings agree; reading 22 distinguishes the products. -/
theorem prime_control : Nat.Prime 10093 ∧ Nat.Prime 12781 ∧ Nat.Prime 9127 ∧ Nat.Prime 11779 ∧
    10093*12781=128998633 ∧ 9127*11779=107506933 ∧ 128998633%2018=1 ∧ 107506933%2018=1 ∧
    ∀i : Fin 22, let j:=i.val+1
      (JacobiEighthParity.characterSum 128998633 (j*128998633/1009):ZMod 2)=
        (JacobiEighthParity.characterSum 107506933 (j*107506933/1009):ZMod 2) ↔ j<22 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by decide,by decide,by decide,by decide,?_⟩
  intro i
  dsimp only
  have x:=FiniteRationalPrefixAmbiguity.raw_four_floors (by norm_num : Nat.Prime 10093)
    (by norm_num : Nat.Prime 12781) (by decide : (10093:ℕ)≠12781) (i.val+1) 1009
  have y:=FiniteRationalPrefixAmbiguity.raw_four_floors (by norm_num : Nat.Prime 9127)
    (by norm_num : Nat.Prime 11779) (by decide : (9127:ℕ)≠11779) (i.val+1) 1009
  rw [show 10093*12781=128998633 by decide] at x
  rw [show 9127*11779=107506933 by decide] at y
  rw [x,y]
  fin_cases i <;> decide +kernel

end PrimeFactors.OddPrefixThirdSpectrum
