import PrimeFactors.EqualProductWaveFifth
import PrimeFactors.ThirdRatioSquareWaveDistance
import PrimeFactors.OddPrefixQuarterCollision

/-! # Finite-grid error for four square waves with a common integer product -/

namespace PrimeFactors.EqualProductWaveFiniteGrid

open Finset EqualProductWaveFifth

def cellBit (a b c e i : ℕ) := (i/a+i/b+i/c+i/e)%2

def raw (a b c e l j : ℕ) := (j*a%l+j*b%l+j*c%l+j*e%l)%2

noncomputable def cells (a b c e : ℕ) := (range (2*a*b)).filter fun i=>cellBit a b c e i=1

noncomputable def sites (a b c e l : ℕ) := (range l).filter fun j=>raw a b c e l j=1

private theorem cast_sign {l : ℕ} (odd : Odd l) (x : ℕ) :
    ((2*x%l:ℕ):ZMod 2)=((2*x/l:ℕ):ZMod 2) := by
  have one : (l:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd)
  have eq:=congrArg (Nat.cast : ℕ→ZMod 2) (Nat.mod_add_div (2*x) l)
  simp only [Nat.cast_add,Nat.cast_mul,one,one_mul,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,
    zero_mul] at eq
  exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)

/-- The finite modular test at the doubled site is exactly the bit in the cell
containing j/l. Doubling accounts for the two sign intervals per wave. -/
theorem at_site {l a b c e : ℕ} (odd : Odd l) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (prod : a*b=c*e) (j : ℕ) :
    raw a b c e l (2*j%l)=cellBit a b c e (2*a*b*j/l) := by
  have ep : 0<e:=Nat.pos_of_mul_pos_left (prod ▸ Nat.mul_pos ap bp)
  let Q:=2*a*b
  have split (m t : ℕ) (tp : 0<t) (eq : Q=(2*m)*t) :
      Q*j/l/t=2*(j*m)/l := by
    rw [eq,Nat.div_div_eq_div_mul,show 2*m*t*j=(2*(j*m))*t by ring,Nat.mul_div_mul_right _ _ tp]
  have term (m : ℕ) : (((2*j%l)*m%l:ℕ):ZMod 2)=((2*(j*m)/l:ℕ):ZMod 2) := by
    rw [Nat.mod_mul_mod,show 2*j*m=2*(j*m) by ring,cast_sign odd]
  have rep : Q=(2*c)*e :=by dsimp [Q]; rw [Nat.mul_assoc,Nat.mul_assoc,prod]
  unfold raw cellBit
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  change _=((Q*j/l/a+Q*j/l/b+Q*j/l/c+Q*j/l/e:ℕ):ZMod 2)
  rw [split b a ap (by dsimp [Q];ring),split a b bp rfl,
    split e c cp (rep.trans (by ring)),split c e ep rep]
  push_cast; simp only [term]; abel

private theorem double_set {l : ℕ} (odd : Odd l) (P : ℕ→Prop) [DecidablePred P] :
    ((range l).filter fun j=>P (2*j%l)).card=((range l).filter P).card := by
  have lp : 0<l := by have:=Nat.odd_iff.mp odd; omega
  let f (j : ℕ):=2*j%l
  have inj : Set.InjOn f ↑(range l) := by
    intro x hx y hy same
    have e : 2*x ≡ 2*y [MOD l] :=same
    exact (e.cancel_left_of_coprime odd.coprime_two_right).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have sub : (range l).image f⊆range l := by
    intro z hz; obtain ⟨j,_,rfl⟩:=mem_image.mp hz; exact mem_range.mpr (Nat.mod_lt _ lp)
  have sur : (range l).image f=range l:=eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj])
  let A:=(range l).filter fun j=>P (f j)
  have eq : A.image f=(range l).filter P := by
    ext z; constructor
    · intro hz; obtain ⟨j,hj,rfl⟩:=mem_image.mp hz
      exact mem_filter.mpr ⟨sub (mem_image.mpr ⟨j,(mem_filter.mp hj).1,rfl⟩),(mem_filter.mp hj).2⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩:=mem_image.mp (sur.symm ▸ (mem_filter.mp hz).1)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(mem_filter.mp hz).2⟩,rfl⟩
  rw [←eq,card_image_of_injOn (inj.mono (filter_subset ..))]

/-- Q=2ab is the number of phase cells, C is the count of different cells,
and H the count of actual modular disagreements on all l sites. -/
theorem grid_error {l a b c e : ℕ} (odd : Odd l) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (prod : a*b=c*e) :
    let Q:=2*a*b
    |(Q:ℤ)*(sites a b c e l).card-(l:ℤ)*(cells a b c e).card|≤(Q:ℤ)*(cells a b c e).card := by
  intro Q
  have lp : 0<l:=by have:=Nat.odd_iff.mp odd; omega
  have qp : 0<Q:=by dsimp [Q]; positivity
  have bound:=ThirdRatioSquareWaveDistance.grid_error qp lp (cells a b c e) (filter_subset ..)
  have eq : ((range l).filter fun j=>Q*j/l∈cells a b c e)=
      ((range l).filter fun j=>raw a b c e l (2*j%l)=1) := by
    apply filter_congr; intro j hj
    have small : Q*j/l<Q:=(Nat.div_lt_iff_lt_mul lp).mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) qp)
    simp only [cells,mem_filter,mem_range,show Q*j/l<2*a*b from small,true_and,at_site odd ap bp cp prod]; rfl
  change |(Q:ℤ)*((range l).filter fun j=>Q*j/l∈cells a b c e).card-_|≤_ at bound
  rw [eq,double_set odd (fun j=>raw a b c e l j=1)] at bound
  exact bound

private theorem count_eq (a b c e : ℕ) : pairDistance a b c e=(cells a b c e).card/(2*a*b:ℕ) := by
  unfold pairDistance; congr 1
  have f (i : ℕ) : (cellBit a b c e i:ℚ)=if cellBit a b c e i=1 then 1 else 0 := by
    rcases Nat.mod_two_eq_zero_or_one (i/a+i/b+i/c+i/e) with z|z <;> simp [cellBit,z]
  change (∑i∈range (2*a*b),(cellBit a b c e i:ℚ))=_
  rw [sum_congr rfl (fun i _=>f i),sum_boole]; rfl

/-- At odd width l the number of actual full-grid differences is at least
(l−2ab)/5. The statement remains valid when l is composite or below 2ab. -/
theorem finite_fifth {l a b c e : ℕ} (odd : Odd l) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (prod : a*b=c*e) (ac : a≠c) (ae : a≠e) :
    l≤5*(sites a b c e l).card+2*a*b := by
  let Q:=2*a*b
  let C:=(cells a b c e).card
  let H:=(sites a b c e l).card
  have qp : 0<Q:=by dsimp [Q]; positivity
  have floor:=universal ap bp cp prod ac ae
  rw [count_eq] at floor
  have cq : (Q:ℚ)≤5*(C:ℚ) := by
    have div := (le_div_iff₀ (by exact_mod_cast qp : 0<(Q:ℚ))).mp floor
    change 1/5*(Q:ℚ)≤C at div; linarith
  have cap : Q≤5*C := by exact_mod_cast cq
  have lower:=(abs_le.mp (grid_error odd ap bp cp prod)).1
  change -(Q*C:ℤ)≤Q*H-l*C at lower
  by_cases small : l≤Q
  · omega
  have ci : (Q:ℤ)≤5*C:=by exact_mod_cast cap
  have lim : (Q:ℤ)≤l:=by exact_mod_cast (show Q≤l by omega)
  have z:=mul_nonneg (sub_nonneg.mpr lim) (sub_nonneg.mpr ci)
  have conclude : (Q:ℤ)*l≤(Q:ℤ)*(5*H+Q) := by nlinarith only [z,lower]
  exact_mod_cast le_of_mul_le_mul_left conclude (by exact_mod_cast qp : 0<(Q:ℤ))

/-- Width at least six cell counts gives disagreement on one sixth of all sites. -/
theorem one_sixth {l a b c e : ℕ} (odd : Odd l) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (prod : a*b=c*e) (ac : a≠c) (ae : a≠e) (large : 6*(2*a*b)≤l) :
    l≤6*(sites a b c e l).card := by
  have:=finite_fifth odd ap bp cp prod ac ae; omega

/-- Seventeen independent uniform full-grid readings miss a difference with
probability below 1/20 in the one-sixth regime. -/
theorem seventeen_samples {H l : ℕ} (lp : 0<l) (inside : H≤l) (density : l≤6*H) :
    (1-(H:ℚ)/l)^17<1/20 := by
  have pos : (0:ℚ)<l := by exact_mod_cast lp
  have top : (H:ℚ)/l≤1 := (div_le_one pos).mpr (by exact_mod_cast inside)
  have incl : (1:ℚ)/6≤H/l := (le_div_iff₀ pos).mpr (by
    have size : (l:ℚ)≤6*H:=by exact_mod_cast density
    linarith)
  have lim:=pow_le_pow_left₀ (sub_nonneg.mpr top) (show 1-(H:ℚ)/l≤5/6 by linarith) 17
  exact lim.trans_lt (by norm_num)

/-- The measured distance can lie outside the continuous shared-divisor
interval. At width 17 the two nonzero half-grid hits have their two negatives. -/
theorem seventeen :
    pairDistance 3 15 5 9=4/9 ∧ (sites 3 15 5 9 17).card=4 ∧ raw 21 75 45 35 101 2=1 := by decide +kernel

open OddPrefixQuarterCollision (measured)
open private PrimeFactors.OddPrefixQuarterCollision.floors from PrimeFactors.OddPrefixQuarterCollision

/-- The selected prime products have the small integer slope pairs (1,12) and
(3,4) at width 149. Exactly 48 distinct sites separate their actual readings. -/
theorem measured_149 : 2683*2843=7627769 ∧ 2089*2239=4677271 ∧
    7627769%298=161 ∧ 4677271%298=161 ∧
    2683%149=1 ∧ 2843%149=12 ∧ 2089%149=3 ∧ 2239%149=4 ∧
    ((range 149).filter fun j => measured 149 7627769 j≠measured 149 4677271 j).card=48 ∧
    (∀j : Fin 13, measured 149 7627769 j=measured 149 4677271 j) ∧
    measured 149 7627769 13≠measured 149 4677271 13 ∧
    13*7627769/149=665510 ∧ 13*4677271/149=408084 := by
  have left (j : ℕ) : measured 149 7627769 j=PrimeFactors.OddPrefixQuarterCollision.floors 2683 2843 149 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=2683) (q:=2843) (by norm_num) (by norm_num) (by decide) j 149
  have right (j : ℕ) : measured 149 4677271 j=PrimeFactors.OddPrefixQuarterCollision.floors 2089 2239 149 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=2089) (q:=2239) (by norm_num) (by norm_num) (by decide) j 149
  simp only [left,right]; decide +kernel

end PrimeFactors.EqualProductWaveFiniteGrid
