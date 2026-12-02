import PrimeFactors.OddPrefixSineSites
import PrimeFactors.OddGridFactorClasses
import PrimeFactors.JacobiPrefixFourierBudget
import PrimeFactors.OddGridHarmonicExceptions

/-! # The sum or difference among the large Fourier modes of a supplied word -/

namespace PrimeFactors.OddGridSpectralReading

open Finset OddPrefixSineWave OddPrefixShiftKernel OddGridProfileMultiplicity
open scoped Classical ComplexConjugate

variable {l : ℕ} [NeZero l]

private noncomputable def C (x : ZMod l) : ℝ := (ZMod.stdAddChar x).re

private theorem cos_sum (x y : ZMod l) :
    C (x+y)=C x*C y-sine x*sine y := by
  simp only [C,sine,AddChar.map_add_eq_mul,Complex.mul_re]

private theorem cos_sub (x y : ZMod l) :
    C (x-y)=C x*C y+sine x*sine y := by
  rw [sub_eq_add_neg,cos_sum]
  simp only [C,sine,←conjugate,Complex.conj_re,Complex.conj_im]
  ring

private theorem cos_double (x : ZMod l) : C (2*x)=1-2*sine x^2 := by
  have n : Complex.normSq (ZMod.stdAddChar x) = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [ZMod.stdAddChar_apply]
  rw [Complex.normSq_apply] at n
  rw [two_mul,cos_sum]
  dsimp only [C,sine]
  linarith

private theorem cos_four (x : ZMod l) : C (4*x)=1-8*sine x^2+8*sine x^4 := by
  have n : Complex.normSq (ZMod.stdAddChar (2*x)) = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [ZMod.stdAddChar_apply]
  have circ : (C (2*x))^2+(sine (2*x))^2=1 := by simpa [C,sine,Complex.normSq_apply,sq] using n
  rw [cos_double] at circ
  rw [show (4:ZMod l)*x=2*(2*x) by ring,cos_double]
  nlinarith only [circ]

private theorem cos_total (a : ZMod l) :
    ∑t : ZMod l,C (t*a)=if a=0 then (l:ℝ) else 0 := by
  rw [show (∑t : ZMod l,C (t*a))=(∑t : ZMod l,ZMod.stdAddChar (t*a)).re from
    (Complex.re_sum ..).symm,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l),ZMod.card]
  split_ifs <;> simp

private theorem cos_cross (a b : ZMod l) : 0≤∑t : ZMod l,C (t*a)*C (t*b) := by
  have eq : 2*(∑t : ZMod l,C (t*a)*C (t*b)) =
      (∑t : ZMod l,C (t*(a+b)))+(∑t : ZMod l,C (t*(a-b))) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [mul_add,mul_sub,cos_sum,cos_sub]; ring
  simp only [cos_total] at eq
  split_ifs at eq <;> linarith [Nat.cast_nonneg (α:=ℝ) l]

private noncomputable def minorant (x : ZMod l) : ℝ := 9-8*C (2*x)-C (4*x)

private theorem minorant_bounds (x : ZMod l) : 0≤minorant x ∧ minorant x≤16*|sine x| := by
  have hi:=sine_le_one x
  let u:=|sine x|
  have h : minorant x=8*u^2*(3-u^2) := by
    simp only [minorant,cos_double,cos_four,u,sq_abs]
    ring
  have pos : 0≤u := abs_nonneg _
  have small : u^2≤1 := (pow_le_pow_left₀ pos hi 2).trans_eq (one_pow _)
  rw [h]
  refine ⟨mul_nonneg (by positivity) (by linarith),?_⟩
  have fact : 0≤u*(1-u)^2*(u+2) := by positivity
  nlinarith only [fact]

private theorem nonconstant {l : ℕ} [Fact l.Prime] (lo : Odd l) (a : (ZMod l)ˣ) :
    (2:ZMod l)*a.val≠0 ∧ (4:ZMod l)*a.val≠0 := by
  have two : (2:ZMod l)≠0 := ((ZMod.isUnit_iff_coprime 2 l).mpr lo.coprime_two_left).ne_zero
  exact ⟨mul_ne_zero two a.ne_zero,by rw [show (4:ZMod l)=2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero two two) a.ne_zero⟩

/-- All two-unit dilations, including coincident and opposite ones, have
mean absolute sine product at least 81/256. -/
theorem absolute_mass {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ) :
    81*(l:ℝ) ≤ 256*∑t : ZMod l,|sine (t*a.val)*sine (t*b.val)| := by
  let A:=a.val
  let B:=b.val
  let Z (x t : ZMod l) := 8*C (t*(2*x))+C (t*(4*x))
  have uz (x : (ZMod l)ˣ) : ∑t : ZMod l,Z x.val t=0 := by
    simp only [Z,sum_add_distrib,←mul_sum,cos_total,if_neg (nonconstant lo x).1,if_neg (nonconstant lo x).2,
      mul_zero,add_zero]
  have cross : 0≤∑t : ZMod l,Z A t*Z B t := by
    dsimp only [Z]
    simp_rw [add_mul,mul_add,mul_assoc,show ∀u v : ℝ,u*(8*v)=8*(u*v) from fun _ _=>by ring]
    simp only [sum_add_distrib,←mul_sum]
    linarith only [cos_cross (2*A) (2*B),cos_cross (2*A) (4*B),cos_cross (4*A) (2*B),cos_cross (4*A) (4*B)]
  have form (x t : ZMod l) : minorant (t*x)=9-Z x t := by
    simp only [minorant,Z,show ∀c : ZMod l,c*(t*x)=t*(c*x) from fun _=>by ring]
    ring
  have low : 81*(l:ℝ)≤∑t : ZMod l,minorant (t*A)*minorant (t*B) := by
    simp_rw [form,show ∀u v : ℝ,(9-u)*(9-v)=81-9*u-9*v+u*v from fun _ _=>by ring]
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,uz,A,B,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    linarith only [cross]
  apply low.trans
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have h:=mul_le_mul (minorant_bounds (t*A)).2 (minorant_bounds (t*B)).2 (minorant_bounds _).1
    (by positivity)
  rw [abs_mul]
  convert h using 1
  ring

/-- Change supplied parity bits to ±1 at the doubled grid site. -/
noncomputable def signs (w : ZMod l→Bit) (t : ZMod l) : ℝ := if w (2*t)=0 then 1 else -1

/-- Frequencies at which the ordinary DFT of the supplied sign word has
normalized absolute value at least 81/256. -/
noncomputable def frequencies (w : ZMod l→Bit) : Finset (ZMod l) :=
  univ.filter (fun k=>81*(l:ℝ)≤256*‖ZMod.dft (fun t=>(signs w t:ℂ)) k‖)

open private PrimeFactors.OddPrefixSineSites.half from PrimeFactors.OddPrefixSineSites

private theorem signs_product {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ) (t : ZMod l) :
    signs (word a b) t*(sine (t*a.val)*sine (t*b.val))=|sine (t*a.val)*sine (t*b.val)| := by
  by_cases zero : t=0
  · simp [zero,sine]
  have info (u : (ZMod l)ˣ) :
      (sine (t*u.val)<0 ∧ column u (2*t)=1) ∨ (0<sine (t*u.val) ∧ column u (2*t)=0) := by
    simpa only [column,mul_assoc] using PrimeFactors.OddPrefixSineSites.half lo (mul_ne_zero zero u.ne_zero)
  rcases info a with ⟨an,ao⟩|⟨ap,az⟩ <;> rcases info b with ⟨bn,bo⟩|⟨bp,bz⟩ <;>
    simp_all [signs,word,abs_mul,abs_of_neg,abs_of_pos,CharTwo.add_self_eq_zero]

private noncomputable def corr (w : ZMod l→Bit) (k : ZMod l) : ℝ := ∑t,signs w t*C (t*k)

private theorem corr_re (w : ZMod l→Bit) (k : ZMod l) :
    corr w k=(ZMod.dft (fun t=>(signs w t:ℂ)) k).re := by
  simp only [ZMod.dft_apply,smul_eq_mul,Complex.re_sum,←conjugate,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,mul_zero,zero_mul,sub_zero,corr,C,mul_comm]

/-- At least one of the true sum and difference frequencies is large.
The sign word at zero uses +1, which also handles the two constant-profile cases. -/
theorem sum_or_difference {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ) :
    a.val-b.val∈frequencies (word a b) ∨ a.val+b.val∈frequencies (word a b) := by
  let W:=word a b
  let u:=a.val-b.val
  let v:=a.val+b.val
  have eq : corr W u-corr W v=2*∑t : ZMod l,|sine (t*a.val)*sine (t*b.val)| := by
    rw [corr,corr,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [←signs_product lo a b,show t*u=t*a.val-t*b.val by dsimp [u]; ring,
      show t*v=t*a.val+t*b.val by dsimp [v]; ring,cos_sub,cos_sum]
    dsimp [W]; ring
  have bound (k : ZMod l) : |corr W k|≤‖ZMod.dft (fun t=>(signs W t:ℂ)) k‖ := by
    rw [corr_re]; exact Complex.abs_re_le_norm _
  have low:=absolute_mass lo a b
  simp only [frequencies,mem_filter,mem_univ,true_and]
  by_contra! h
  change _ ∧ _ at h
  have x:= (le_abs_self (corr W u)).trans (bound u)
  have y:= (neg_le_abs (corr W v)).trans (bound v)
  change 256*‖ZMod.dft (fun t=>(signs W t:ℂ)) u‖ < 81*(l:ℝ) ∧
    256*‖ZMod.dft (fun t=>(signs W t:ℂ)) v‖ < 81*(l:ℝ) at h
  linarith only [x,y,h.1,h.2,eq,low]

/-- Parseval permits at most nine frequency residues above the threshold,
including both signs of a nonzero frequency. -/
theorem card_frequencies (w : ZMod l→Bit) : (frequencies w).card≤9 := by
  let f (t : ZMod l) : ℂ:=signs w t
  let S:=frequencies w
  have one (t : ZMod l) : ‖f t‖^2=1 := by dsimp only [f,signs]; split_ifs <;> norm_num
  have energy : ∑k : ZMod l,‖ZMod.dft f k‖^2=(l:ℝ)^2 := by
    rw [JacobiPrefixFourierBudget.parseval]
    simp [one,pow_two]
  have count : (S.card:ℝ)*(81*(l:ℝ))^2≤256^2*(l:ℝ)^2 := by
    calc
      _ = ∑_k∈S,(81*(l:ℝ))^2 := by simp
      _ ≤ ∑k∈S,(256*‖ZMod.dft f k‖)^2 := by
        apply sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 2
      _ ≤ ∑k : ZMod l,(256*‖ZMod.dft f k‖)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = _ := by simp only [mul_pow,←mul_sum,energy]
  apply le_of_not_gt
  intro hi
  have bigger : (10:ℝ)≤S.card := by exact_mod_cast hi
  have pos : 0<(l:ℝ)^2 := by exact pow_pos (by exact_mod_cast NeZero.pos l) 2
  nlinarith only [count,mul_le_mul_of_nonneg_right bigger (sq_nonneg (81*(l:ℝ))),pos]

private noncomputable def roots (k P : ZMod l) : Finset (ZMod l) :=
  univ.filter (fun x=>x^2-k*x+P=0)

/-- Possible first residues obtained from the public product and the large
frequencies. A supplied complete word can test the remaining candidates. -/
noncomputable def firstEndings (P : ZMod l) (w : ZMod l→Bit) : Finset (ZMod l) :=
  (frequencies w).biUnion fun k=>roots k P∪roots k (-P)

theorem true_ending {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ) :
    a.val∈firstEndings (a.val*b.val) (word a b) := by
  rcases sum_or_difference lo a b with diff|sum
  · refine mem_biUnion.mpr ⟨_,diff,mem_union_right _ ?_⟩
    exact mem_filter.mpr ⟨mem_univ _,by ring⟩
  · refine mem_biUnion.mpr ⟨_,sum,mem_union_left _ ?_⟩
    exact mem_filter.mpr ⟨mem_univ _,by ring⟩

theorem card_firstEndings {l : ℕ} [Fact l.Prime] (P : ZMod l) (w : ZMod l→Bit) :
    (firstEndings P w).card ≤ 36 := by
  have two (k c : ZMod l) : (roots k c).card≤2 := by
    simpa only [roots,one_mul,neg_mul,sub_eq_add_neg] using
      OddGridHarmonicExceptions.quadratic_bound (1:ZMod l) (-k) c (Or.inl one_ne_zero)
  calc
    _ ≤ ∑k∈frequencies w, (roots k P∪roots k (-P)).card := card_biUnion_le
    _ ≤ ∑_k∈frequencies w,4 := sum_le_sum fun k _=>(card_union_le ..).trans (Nat.add_le_add (two k P) (two k (-P)))
    _ ≤ 36 := by simp; have := card_frequencies w; omega

/-- Turn the actual half-grid bits and product remainder modulo 2l into
the complete residue word. Only the positive sites through floor(l/2) are read. -/
noncomputable def supplied (r : ℕ) (bits : ℕ→Bit) (j : ZMod l) : Bit :=
  if j=0 then 0 else
    let i:=if j.val≤l/2 then j.val else (-j).val
    bits i-(i*r/l:ℕ)-(i/l:ℕ)

open private PrimeFactors.OddGridFactorClasses.from_reading from PrimeFactors.OddGridFactorClasses
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery

theorem supplied_eq {p q l : ℕ} [NeZero l] (lo : Odd l) (pp : p.Prime) (qp : q.Prime)
    (pq : p≠q) (po : Odd p) (qo : Odd q) (pu : p.Coprime l) (qu : q.Coprime l)
    (bits : ℕ→Bit) (data : ∀j,0<j → j≤l/2 → bits j=(JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit)) :
    supplied ((p*q)%(l*2)) bits=word (ZMod.unitOfCoprime p pu) (ZMod.unitOfCoprime q qu) := by
  let a:=ZMod.unitOfCoprime p pu
  let b:=ZMod.unitOfCoprime q qu
  have low (j : ZMod l) (nz : j≠0) (early : j.val≤l/2) :
      bits j.val-(j.val*((p*q)%(l*2))/l:ℕ)-(j.val/l:ℕ)=word a b j := by
    have read:=PrimeFactors.OddGridFactorClasses.from_reading lo pp qp pq po qo pu qu j.val
    rw [ZMod.natCast_zmod_val] at read
    rw [data _ (Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr nz)) early]
    exact read.symm
  funext j
  by_cases nz : j=0
  · simp [nz,supplied,word,column]
  · simp only [supplied,if_neg nz]
    by_cases early : j.val≤l/2
    · simpa only [if_pos early] using low j nz early
    · rw [if_neg early]
      haveI : NeZero j:=⟨nz⟩
      have idx:=ZMod.val_neg_of_ne_zero j
      rw [low (-j) (neg_ne_zero.mpr nz) (by omega)]
      simp only [word,PrimeFactors.OddPrimePrefixRecovery.opposite lo _ nz,a,b]
      have cancel (x y : Bit) : 1+x+(1+y)=x+y := by
        calc
          _ = (1+1)+(x+y) := by abel
          _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]
      exact cancel ..

/-- Every distinct odd prime pair coprime to the odd prime grid has a
true first ending in the list formed entirely from the supplied data. -/
theorem measured {p q l : ℕ} [Fact l.Prime] (lo : Odd l) (pp : p.Prime) (qp : q.Prime)
    (pq : p≠q) (po : Odd p) (qo : Odd q) (pu : p.Coprime l) (qu : q.Coprime l)
    (bits : ℕ→Bit) (data : ∀j,0<j → j≤l/2 → bits j=(JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit)) :
    (p:ZMod l)∈firstEndings (p*q) (supplied ((p*q)%(l*2)) bits) := by
  rw [supplied_eq lo pp qp pq po qo pu qu bits data]
  simpa only [ZMod.coe_unitOfCoprime,Nat.cast_mul] using true_ending lo (ZMod.unitOfCoprime p pu) (ZMod.unitOfCoprime q qu)

end PrimeFactors.OddGridSpectralReading
