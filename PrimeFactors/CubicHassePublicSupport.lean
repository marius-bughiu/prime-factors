import PrimeFactors.CubicHasseSupport
import PrimeFactors.CubicHasseUnitTwistDegree

/-! All nonzero exponents in the mixed public translation polynomial.
The output describes the structure using the two prime factors. -/
noncomputable section
namespace PrimeFactors.CubicHassePublicSupport
open Polynomial CubicHasseCoefficient CubicHasseFrobenius CubicHasseSextic
open scoped Polynomial
open private product_half choose_unit from PrimeFactors.TranslatedHasse
open private coeff_compressed scale_coefficient cross from PrimeFactors.CubicHasseUnitTwists

private theorem at_partner {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (hq : q=2*k+1) (split : q%3=1) (band : 3*a+2<q) {b : ZMod q} (unit : b≠0) (j : ℕ) :
    (shift (model b) ((p*q-1)/2)).coeff j≠0 ↔
      ∃ s,j=q*(3*s+2) ∧ s≤a ∧ 3*s+2+(p-1)%q<q := by
  have half : p=2*(3*a+2)+1:=by omega
  have dg : (model b).natDegree≤3:=by unfold model;compute_degree
  have ord : ((model b)^k).coeff (2*k)≠0:=by
    rw [coefficient,if_pos (by omega : 3∣2*k)]
    exact mul_ne_zero (pow_ne_zero _ unit) (choose_unit (by omega) (by omega))
  have slot (s : ℕ) : (shift (model b) (3*a+2)).coeff (3*s+2)≠0 ↔
      s≤a ∧ 3*s+2+(p-1)%q<q := by
    change (cross a b).coeff (3*s+2)≠0 ↔ _
    rw [scale_coefficient,mul_ne_zero_iff,and_iff_left (pow_ne_zero _ unit),←coeff_compressed,
      CubicHasseUnitTwistDegree.support band,show p-1=6*a+4 by omega]
  rw [Nat.mul_comm p q,product_half hq half,polynomial_product hq dg,←ZMod.expand_card,coeff_C_mul,
    mul_ne_zero_iff,and_iff_right ord,coeff_expand (Fact.out : q.Prime).pos]
  constructor
  · intro non
    split at non
    · rename_i div
      let m:=j/q
      have form : m%3=2 := by
        by_contra nf
        have nod : ¬3∣m+2*(3*a+2):=by omega
        change (shift (model b) (3*a+2)).coeff m≠0 at non
        rw [shift,hasseDeriv_coeff,coefficient,if_neg nod,mul_zero] at non
        exact non rfl
      have rep : m=3*(m/3)+2:=by omega
      have ind : j=q*m:= (Nat.mul_div_cancel' div).symm
      apply Exists.intro (m/3)
      refine ⟨ind.trans (congrArg (q*·) rep), (slot _).mp ?_⟩
      rw [←rep];exact non
    · exact (non rfl).elim
  · rintro ⟨s,rfl,active⟩
    rw [if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ (Fact.out : q.Prime).pos]
    exact (slot _).mpr active

/-- The arithmetic progression q(2+3s) stops at the last carry-free slot.
All statements concern the integer coefficient reduced modulo the product. -/
theorem support {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (hq : q=2*k+1) (split : q%3=1) (band : 3*a+2<q) {b : ℤ} (unit : (b:ZMod q)≠0) (j : ℕ) :
    ((shift (model b) ((p*q-1)/2)).coeff j:ZMod (p*q))≠0 ↔
      ∃ s,j=q*(3*s+2) ∧ s≤a ∧ 3*s+2+(p-1)%q<q := by
  let v:=(shift (model b) ((p*q-1)/2)).coeff j
  have local_eq (l : ℕ) : (v:ZMod l)=(shift (model (b:ZMod l)) ((p*q-1)/2)).coeff j := by
    change Int.castRingHom (ZMod l) ((shift _ _).coeff j)=_
    rw [←coeff_map,map_shift];simp [model]
  have fld:=(CubicHasseSupport.first_index hp hq split band unit).1
  have vanish : (v:ZMod p)=0:=by rw [local_eq,fld,coeff_zero]
  have co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr (by omega)
  let e:=ZMod.chineseRemainder co
  have equival : (v:ZMod (p*q))=0 ↔ (v:ZMod q)=0 := by
    rw [←e.injective.eq_iff,map_intCast,map_zero,Prod.ext_iff]
    change ((v:ZMod p)=0 ∧ (v:ZMod q)=0) ↔ _
    simp [vanish]
  change (v:ZMod (p*q))≠0 ↔ _
  refine (not_congr equival).trans ?_
  rw [local_eq];exact at_partner hp hq split band unit j

end PrimeFactors.CubicHassePublicSupport
