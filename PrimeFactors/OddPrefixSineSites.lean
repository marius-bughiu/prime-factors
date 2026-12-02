import PrimeFactors.OddPrefixSineWave
import PrimeFactors.OddPrimePrefixRecovery

/-! # Negative four-sine sites and disagreements on the first half-grid

Doubling the additive-character argument changes its half-circle sign to
the parity of a canonical residue. The two opposite nonzero sites make
equal contributions to the Hamming distance. -/

namespace PrimeFactors.OddPrefixSineSites

open Finset OddPrefixSineWave OddPrefixShiftKernel
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery
open scoped Classical

private theorem positive {l : ℕ} [NeZero l] {x : ZMod l} (pos : 0<x.val)
    (low : 2*x.val<l) : 0<sine x := by
  let t : ℝ := 2*Real.pi*x.val/l
  have lp : 0<(l:ℝ):=by exact_mod_cast NeZero.pos l
  have h : ZMod.stdAddChar x=Complex.exp ((t:ℂ)*Complex.I) := by
    have e:=ZMod.stdAddChar_coe (N:=l) (x.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at e
    rw [e]; push_cast [t]; congr 1; ring
  have xp : (0:ℝ)<x.val:=by exact_mod_cast pos
  have lo : 2*(x.val:ℝ)<l:=by exact_mod_cast low
  have bound : t<Real.pi := by
    change 2*Real.pi*x.val/l<Real.pi
    rw [div_lt_iff₀ lp]
    nlinarith only [mul_lt_mul_of_pos_left lo Real.pi_pos]
  have sp:=Real.sin_pos_of_pos_of_lt_pi (show 0<t by dsimp [t]; positivity) bound
  simpa only [sine,h,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,
    Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using sp

private theorem sine_neg {l : ℕ} [NeZero l] (x : ZMod l) : sine (-x) = -sine x := by
  rw [sine,←conjugate]; simp [sine]

private theorem half {l : ℕ} [NeZero l] (odd : Odd l) {x : ZMod l} (nz : x≠0) :
    (sine x<0 ∧ (((2*x).val:ℕ):Bit)=1) ∨ (0<sine x ∧ (((2*x).val:ℕ):Bit)=0) := by
  have bound:=x.val_lt
  have pos : 0<x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr nz)
  have dbl : (2*x).val=2*x.val%l := by
    have eq : ((2*x.val:ℕ):ZMod l)=2*x:=by simp
    rw [←eq,ZMod.val_natCast]
  by_cases lo : 2*x.val<l
  · right
    refine ⟨positive pos lo,?_⟩
    rw [dbl,Nat.mod_eq_of_lt lo,Nat.cast_mul,show ((2:ℕ):Bit)=0 by decide,zero_mul]
  · have parity:=Nat.odd_iff.mp odd
    have le : l≤2*x.val:=by omega
    have modVal : 2*x.val%l=2*x.val-l:=by
      rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega)]
    haveI : NeZero x:=⟨nz⟩
    have val:=ZMod.val_neg_of_ne_zero x
    have p:=positive (x:= -x) (by omega) (by omega)
    rw [sine_neg] at p
    have oddCast : (l:Bit)=1:=(ZMod.natCast_eq_natCast_iff ..).mpr parity
    left; refine ⟨by linarith,?_⟩
    rw [dbl,modVal,Nat.cast_sub le,Nat.cast_mul,oddCast,show ((2:ℕ):Bit)=0 by decide,zero_mul]
    decide

/-- At the doubled site the two-column parities disagree exactly when the
four sine factors have a negative product. -/
theorem negative_iff {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ) (t : ZMod l) :
    signal a.val b.val c.val e.val t<0 ↔
      column a (2*t)+column b (2*t)≠column c (2*t)+column e (2*t) := by
  by_cases zero : t=0
  · simp [zero,signal,sine,column]
  have cases' (x : (ZMod l)ˣ) :
      (sine (t*x.val)<0 ∧ column x (2*t)=1) ∨ (0<sine (t*x.val) ∧ column x (2*t)=0) := by
    simpa only [column,mul_assoc] using half lo (mul_ne_zero zero x.ne_zero)
  rcases cases' a with ⟨aa,ea⟩|⟨aa,ea⟩ <;> rcases cases' b with ⟨ab,eb⟩|⟨ab,eb⟩ <;>
    rcases cases' c with ⟨ac,ec⟩|⟨ac,ec⟩ <;> rcases cases' e with ⟨ae,ee⟩|⟨ae,ee⟩ <;>
    simp_all [signal,mul_neg_iff,mul_pos_iff,CharTwo.add_self_eq_zero,not_lt_of_gt]

/-- Each symmetric nonzero residue event has two representatives for
every positive representative in the first half of an odd grid. -/
theorem symmetric_count {l : ℕ} [NeZero l] (lo : Odd l) (P : ZMod l → Prop)
    (zero : ¬P 0) (neg : ∀j,P (-j) ↔ P j) :
    (univ.filter P).card=2*((Icc 1 (l/2)).filter (fun j : ℕ=>P (j:ZMod l))).card := by
  let S:=(Icc 1 (l/2)).filter (fun j : ℕ=>P (j:ZMod l))
  let L:=S.image (fun j : ℕ=>(j:ZMod l))
  have lp:=NeZero.pos l
  have jo:=Nat.odd_iff.mp lo
  have info {j : ℕ} (hj : j∈S) : 0<j ∧ j≤l/2 ∧ P (j:ZMod l) := by
    obtain ⟨inc,prop⟩:=mem_filter.mp hj
    exact ⟨(mem_Icc.mp inc).1,(mem_Icc.mp inc).2,prop⟩
  have val {j : ℕ} (hj : j∈S) : (j:ZMod l).val=j :=
    (ZMod.val_natCast l j).trans (Nat.mod_eq_of_lt (by have z:=info hj; omega))
  have low {x : ZMod l} : x∈L ↔ (0<x.val ∧ x.val≤l/2 ∧ P x) := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=mem_image.mp h
      rw [val hj]; exact info hj
    · rintro ⟨xp,xlo,h⟩
      exact mem_image.mpr ⟨x.val,mem_filter.mpr ⟨mem_Icc.mpr ⟨xp,xlo⟩,by simpa using h⟩,ZMod.natCast_zmod_val _⟩
  have size : L.card=S.card := by
    apply card_image_of_injOn
    intro i hi j hj eq
    exact (val hi).symm.trans ((congrArg ZMod.val eq).trans (val hj))
  have high {x : ZMod l} : x∈L.image Neg.neg ↔ -x∈L := by
    constructor
    · intro h; obtain ⟨y,hy,rfl⟩:=mem_image.mp h; simpa using hy
    · intro h; exact mem_image.mpr ⟨-x,h,neg_neg x⟩
  have split : univ.filter P=L∪L.image Neg.neg := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_union,high,low,neg]
    constructor
    · intro h
      have nz : x≠0:=by rintro rfl; exact zero h
      haveI : NeZero x:=⟨nz⟩
      have xv:=x.val_lt
      have xp := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr nz)
      rw [ZMod.val_neg_of_ne_zero]
      by_cases first : x.val≤l/2
      · exact Or.inl ⟨xp,first,h⟩
      · exact Or.inr ⟨by omega,by omega,h⟩
    · rintro (h|h) <;> exact h.2.2
  have dis : Disjoint L (L.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x h hn
    obtain ⟨xp,xlo,_⟩:=low.mp h
    obtain ⟨_,upper,_⟩:=low.mp (high.mp hn)
    haveI : NeZero x:=⟨fun z=>by simp [z] at xp⟩
    rw [ZMod.val_neg_of_ne_zero] at upper
    omega
  rw [split,card_union_of_disjoint dis,card_image_of_injective _ neg_injective,size,two_mul]

/-- Exactly twice the half-grid Hamming distance is the number of
negative four-sine sites on the complete residue circle. -/
theorem negative_sites {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ) :
    ((univ : Finset (ZMod l)).filter (fun t=>signal a.val b.val c.val e.val t<0)).card =
    2*((Icc 1 (l/2)).filter (fun j : ℕ=>column a j+column b j≠column c j+column e j)).card := by
  let P (j : ZMod l):=column a j+column b j≠column c j+column e j
  have zero : ¬P 0:=by simp [P,column]
  have refl (j : ZMod l) : P (-j) ↔ P j := by
    by_cases nz : j=0
    · simp [nz]
    · simp only [P,PrimeFactors.OddPrimePrefixRecovery.opposite lo _ nz]
      have h (x y : Bit) : 1+x+(1+y)=x+y := by
        calc _ = (1+1)+(x+y) := by abel
             _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]
      rw [h,h]
  calc
    _ = (univ.filter P).card := by
      let unit : IsUnit (2:ZMod l):=(ZMod.isUnit_iff_coprime 2 l).mpr lo.coprime_two_left
      have bij : Function.Bijective (fun t=>(2:ZMod l)*t) := by
        obtain ⟨u,hu⟩:=unit; rw [←hu]; exact u.mulLeft.bijective
      apply card_bijective (fun t=>(2:ZMod l)*t) bij
      intro t
      simpa only [mem_filter,mem_univ,true_and] using negative_iff lo a b c e t
    _ = _ := by
      convert symmetric_count lo P zero refl using 1 <;> first
        | (congr 1; ext j; simp only [mem_filter,P])
        | (congr 2; ext j; simp only [mem_filter,P])

end PrimeFactors.OddPrefixSineSites
