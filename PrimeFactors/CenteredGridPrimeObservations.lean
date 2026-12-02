import PrimeFactors.CenteredGridPrimeBands
import PrimeFactors.PrefixSignPrimeFrequency

namespace PrimeFactors.CenteredGridPrimeObservations

open Finset CenteredGridPrimeBands
open LastGridPrimeFrequency (start W)
open private PrimeFactors.RationalPrefixSignBalance.canonical from PrimeFactors.RationalPrefixSignBalance
open private PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] JointDyadicPrimeFrequency.population JointDyadicPrimeFrequency.eligible
attribute [local irreducible] T band

abbrev Cell := U×U
abbrev Offset := {t : ℤ // t.natAbs≤1}
abbrev Word := PrefixSignPrimeFrequency.Word × (ℕ → Offset → ℤ)

noncomputable def measured (N : ℕ) : Word :=
  (PrefixSignPrimeFrequency.measured N,fun j t=>CenteredJacobiIncrements.increment N j t.val)

private noncomputable def den : RationalPrefixSignBalance.Denominator T := ⟨64,by decide,width_dvd⟩
private noncomputable def res (z : Cell) := (z.1*z.2).val.val
noncomputable def word (z : Cell) : Word :=
  ((res z%128,RationalPrefixSignBalance.profile z den),
    fun j t=>CenteredJacobiIncrements.increment (res z+T) j t.val)

noncomputable def sign (z : Cell) := PrefixSignPrimeFrequency.positive z.1.val.val z.2.val.val
noncomputable def flip (z : Cell) : Cell := (-z.1,-z.2)

private theorem res_congr (z : Cell) : z.1.val.val*z.2.val.val≡res z [MOD T] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [res,Nat.cast_mul,ZMod.natCast_zmod_val,Units.val_mul]

theorem involution : Function.Involutive flip := by intro z; simp [flip]
private theorem flipped_res (z : Cell) : res (flip z)=res z := by simp [res,flip]

theorem flipped_word (z : Cell) : word (flip z)=word z := by
  unfold word
  rw [flipped_res]
  simp only [flip,RationalPrefixSignBalance.profile_neg]

theorem flipped_sign {z : Cell} (gate : res z%8=1) : sign (flip z)=!sign z := by
  have div : 8∣T:=(by decide : 8∣128).trans width_dvd
  have x:=Nat.mod_eq_zero_of_dvd (div.trans (PrimeFactors.RationalPrefixSignBalance.canonical z.1))
  have y:=Nat.mod_eq_zero_of_dvd (div.trans (PrimeFactors.RationalPrefixSignBalance.canonical z.2))
  have a : (z.1.val.val*z.2.val.val)%8=1:=Eq.trans ((res_congr z).of_dvd div) gate
  have low:=PrimeFactors.TripledDyadicPrefix.equal_low _ _ a
  have od:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (z.1.val.val*z.2.val.val)%2=1 by omega))
  have po:=Nat.odd_iff.mp od.1
  simp only [sign,flip,PrefixSignPrimeFrequency.positive]
  by_cases b:(z.1.val.val+z.2.val.val)%8=2
  · rw [decide_eq_true b]; exact decide_eq_false (by omega)
  · rw [decide_eq_false b]; exact decide_eq_true (by omega)

noncomputable def selected (keep : Word → Prop) : Finset Cell :=
  univ.filter (fun z=>res z%8=1 ∧ keep (word z))
noncomputable def good (keep : Word → Prop) (guess : Word → Bool) : Finset Cell :=
  (selected keep).filter (fun z=>guess (word z)=sign z)

theorem flip_good (keep : Word → Prop) (guess : Word → Bool) :
    (good keep guess).image flip=selected keep\good keep guess := by
  have refl (z : Cell) : flip z∈selected keep ↔ z∈selected keep := by
    simp only [selected,mem_filter,mem_univ,true_and,flipped_res,flipped_word]
  have exchanged (z : Cell) : flip z∈selected keep\good keep guess ↔ z∈good keep guess := by
    simp only [good,mem_sdiff,mem_filter,refl,flipped_word]
    by_cases h : z∈selected keep
    · have k := (mem_filter.mp h).2.1
      rw [flipped_sign k]; cases guess (word z) <;> cases sign z <;> simp [h]
    · simp [h]
  ext z
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    exact (exchanged a).mpr ha
  · intro h
    exact mem_image.mpr ⟨flip z,(exchanged (flip z)).mp (by rw [involution]; exact h),involution z⟩

noncomputable def rectangle (z : Cell) : Finset (ℕ×ℕ) := band false z.1 ×ˢ band true z.2
noncomputable def population (C : Finset Cell) := C.biUnion rectangle

private theorem loc {s : Bool} {a : U} {p : ℕ} : p∈band s a ↔
    p.Prime ∧ p%T=a.val.val ∧ start s<p ∧ p≤start s+W := by rw [band]; exact WideResiduePrimeSupply.mem_band

theorem mem_population {C : Finset Cell} {p q : ℕ} : (p,q)∈population C ↔
    ∃ z∈C,p∈band false z.1 ∧ q∈band true z.2 := by simp [population,rectangle]

theorem total (C : Finset Cell) : (population C).card=∑ z∈C,(rectangle z).card := by
  apply card_biUnion
  intro a _ b _ ne
  apply disjoint_left.mpr
  rintro ⟨p,q⟩ ha hb
  obtain ⟨pa,qa⟩:=mem_product.mp ha
  obtain ⟨pb,qb⟩:=mem_product.mp hb
  apply ne
  apply Prod.ext <;> apply Units.ext <;> apply ZMod.val_injective T
  · exact (loc.mp pa).2.1.symm.trans (loc.mp pb).2.1
  · exact (loc.mp qa).2.1.symm.trans (loc.mp qb).2.1

theorem prime_unit {s : Bool} {p : ℕ} (pp : p.Prime) (lower : start s<p) : p.Coprime T :=
  pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by rw [modulus]; decide +kernel)
    ((source_domain s).2.1.trans_lt lower))

private theorem actual_of_residues {p q : ℕ} {z : Cell} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (px : p.Coprime T) (qx : q.Coprime T)
    (pr : p%T=z.1.val.val) (qr : q%T=z.2.val.val) :
    (p*q)%8=res z%8 ∧ PrefixSignPrimeFrequency.positive p q=sign z ∧
    ((p*q)%8=1 → measured (p*q)=word z) := by
  have pz : ZMod.unitOfCoprime p px=z.1 := by
    apply Units.ext; apply ZMod.val_injective T; simpa only [ZMod.coe_unitOfCoprime,ZMod.val_natCast] using pr
  have qz : ZMod.unitOfCoprime q qx=z.2 := by
    apply Units.ext; apply ZMod.val_injective T; simpa only [ZMod.coe_unitOfCoprime,ZMod.val_natCast] using qr
  have pc : p≡z.1.val.val [MOD T] := Eq.trans pr (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
  have qc : q≡z.2.val.val [MOD T] := Eq.trans qr (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
  have prod := (pc.mul qc).trans (res_congr z)
  have eight : 8∣T:=(by decide : 8∣128).trans width_dvd
  refine ⟨prod.of_dvd eight,?_,?_⟩
  · unfold PrefixSignPrimeFrequency.positive sign
    change decide ((p+q)%8=2)=decide ((z.1.val.val+z.2.val.val)%8=2)
    rw [show (p+q)%8=_ from (pc.add qc).of_dvd eight]
  intro one
  apply Prod.ext
  · apply Prod.ext
    · exact prod.of_dvd width_dvd
    · funext j
      simpa only [pz,qz] using RationalPrefixSignBalance.prime_profile pp qp ne px qx den j
  · funext j t
    have same : p*q≡res z+T [MOD T] := prod.trans (by simp [Nat.ModEq])
    exact CenteredJacobiIncrements.periodic (pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ qp.pos))
      (by have gt : 1<T := by rw [modulus]; decide +kernel
          omega) one (Eq.trans (same.of_dvd eight).symm one)
      (same.of_dvd wheel_dvd) j t.val t.property

private theorem actual {p q : ℕ} {z : Cell} (x : p∈band false z.1) (y : q∈band true z.2) :
    (p*q)%8=res z%8 ∧ PrefixSignPrimeFrequency.positive p q=sign z ∧
    ((p*q)%8=1 → measured (p*q)=word z) := by
  obtain ⟨pp,pr,lo,hi⟩:=loc.mp x
  obtain ⟨qp,qr,lo',_⟩:=loc.mp y
  have px:=prime_unit pp lo
  have qx:=prime_unit qp lo'
  have ne : p≠q := (hi.trans_lt (show start false+W<q from (by decide +kernel : start false+W=start true) ▸ lo')).ne
  exact actual_of_residues pp qp ne px qx pr qr

/-- The measured word at 131·139 is attained by a pair of unit endings. -/
theorem example_attained : (selected (fun w=>w=measured 18209)).Nonempty := by
  have px : (131:ℕ).Coprime T := by rw [modulus]; decide +kernel
  have qx : (139:ℕ).Coprime T := by rw [modulus]; decide +kernel
  let z : Cell := (ZMod.unitOfCoprime 131 px,ZMod.unitOfCoprime 139 qx)
  have both:=actual_of_residues (z:=z) (by decide +kernel : Nat.Prime 131)
    (by decide +kernel : Nat.Prime 139) (by decide) px qx
    (ZMod.val_natCast ..).symm (ZMod.val_natCast ..).symm
  have gate : (131*139)%8=1 := by decide
  refine ⟨z,?_⟩
  simp only [selected,mem_filter,mem_univ,true_and]
  exact ⟨both.1.symm.trans gate,(both.2.2 gate).symm⟩

/-- Selection and prediction refer to precisely the actual measured values
over the full two-band prime population of eligible products. -/
theorem measured_event (keep : Word → Prop) (guess : Word → Bool) {p q : ℕ} :
    ((p,q)∈population (selected keep) ↔
      (p,q)∈JointDyadicPrimeFrequency.population JointDyadicPrimeFrequency.eligible ∧ keep (measured (p*q))) ∧
    ((p,q)∈population (good keep guess) ↔
      (p,q)∈population (selected keep) ∧ guess (measured (p*q))=PrefixSignPrimeFrequency.positive p q) := by
  constructor
  · constructor
    · intro h
      obtain ⟨z,hz,x,y⟩:=mem_population.mp h
      obtain ⟨gate,obs⟩:=(mem_filter.mp hz).2
      obtain ⟨pp,_,lo,hi⟩:=loc.mp x
      obtain ⟨qp,_,lo',hi'⟩:=loc.mp y
      obtain ⟨prod,_,read⟩:=actual x y
      have g:=prod.trans gate
      exact ⟨JointDyadicPrimeFrequency.mem_sample.mpr ⟨pp,qp,lo,hi,lo',hi',g⟩,by rw [read g]; exact obs⟩
    · rintro ⟨pop,obs⟩
      obtain ⟨pp,qp,lo,hi,lo',hi',gate⟩:=JointDyadicPrimeFrequency.mem_sample.mp pop
      let z:Cell:=(ZMod.unitOfCoprime p (prime_unit pp lo),ZMod.unitOfCoprime q (prime_unit qp lo'))
      have x : p∈band false z.1:=loc.mpr ⟨pp,(ZMod.val_natCast ..).symm,lo,hi⟩
      have y : q∈band true z.2:=loc.mpr ⟨qp,(ZMod.val_natCast ..).symm,lo',hi'⟩
      obtain ⟨prod,_,read⟩:=actual x y
      exact mem_population.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,prod.symm.trans gate,read gate ▸ obs⟩,x,y⟩
  · constructor
    · intro h
      obtain ⟨z,hz,x,y⟩:=mem_population.mp h
      obtain ⟨hs,ok⟩:=mem_filter.mp hz
      have g:=(actual x y).1.trans (mem_filter.mp hs).2.1
      exact ⟨mem_population.mpr ⟨z,hs,x,y⟩,by rw [(actual x y).2.2 g,(actual x y).2.1]; exact ok⟩
    · rintro ⟨h,ok⟩
      obtain ⟨z,hs,x,y⟩:=mem_population.mp h
      have g:=(actual x y).1.trans (mem_filter.mp hs).2.1
      rw [(actual x y).2.2 g,(actual x y).2.1] at ok
      exact mem_population.mpr ⟨z,mem_filter.mpr ⟨hs,ok⟩,x,y⟩

/-- At the second center the control word contains a nonzero prefix parity
and both possible nonzero Jacobi signs. -/
theorem control : 131*139=18209 ∧ Nat.Prime 131 ∧ Nat.Prime 139 ∧
    18209%128=33 ∧ (measured 18209).1.2 2=1 ∧
    CenteredJacobiIncrements.increment 18209 2 (-1) = -1 ∧
    CenteredJacobiIncrements.increment 18209 2 0 = 1 ∧
    CenteredJacobiIncrements.increment 18209 2 1 = -1 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · have e:=FiniteRationalPrefixAmbiguity.raw_four_floors (p:=131) (q:=139)
      (by decide) (by decide) (by decide) 2 64
    exact e.trans (by decide)
  all_goals norm_num [CenteredJacobiIncrements.increment]

end PrimeFactors.CenteredGridPrimeObservations
