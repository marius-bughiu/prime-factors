import PrimeFactors.ShortPrefixFifthBit
import PrimeFactors.NinthPrefixRefinement

/-! # A one-eleventh cutoff obstruction on grids whose modulus is coprime to 55

Write `5u = −1` modulo the common period. The pairs (1,11u) and (11,u)
have the same product. Before one eleventh their raw parities vanish, even
at denominators divisible by three. -/

namespace PrimeFactors.EleventhPrefixObstruction

open JacobiEighthParity
open private PrimeFactors.ShortPrefixFifthBit.realize PrimeFactors.ShortPrefixFifthBit.profile
  from PrimeFactors.ShortPrefixFifthBit

/-- Multiplication by 11 adds an even integer to this floor below one eleventh. -/
theorem floor_parity {d u j : ℕ} (inverse : d∣5*u+1) (short : 11*j<d) :
    j*(11*u)/d ≡ j*u/d [MOD 2] := by
  rcases j with _|j
  · simp [Nat.ModEq]
  set z := j+1
  have zp : 0<z := Nat.succ_pos _
  have dp : 0<d := by omega
  let r := (z*u)%d
  let k := (z*u)/d
  obtain ⟨t,ht⟩ := inverse
  have rem : r+d*k=z*u := Nat.mod_add_div ..
  have small : r<d := Nat.mod_lt _ dp
  have divides : d∣5*r+z := by
    have h := ((Nat.mod_modEq (z*u) d).mul_left 5).add_right z
    apply Nat.modEq_zero_iff_dvd.mp
    apply h.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨z*t,by calc
      5*(z*u)+z = z*(5*u+1) := by ring
      _ = d*(z*t) := by rw [ht]; ring⟩
  have bound := Nat.le_of_dvd (by omega : 0<5*r+z) divides
  have enough : 2*z≤r := by omega
  have eq : z*(11*u) = (r-2*z)+d*(k+2*(z*t)) := by
    have h₁ := Nat.sub_add_cancel enough
    have h₂ : 2*(z*(5*u+1))=2*(z*(d*t)) := by rw [ht]
    nlinarith only [h₁,h₂,rem]
  change z*(11*u)/d ≡ k [MOD 2]
  rw [eq,Nat.add_mul_div_left _ _ dp,Nat.div_eq_of_lt (by omega : r-2*z<d),zero_add]
  change _%2=k%2
  omega

/-- Any common period divisible by 32 and coprime to both 5 and 11 supports
two genuine prime pairs, above any bound and both prime to three. Their
products agree modulo the full period, their oriented low sums are 18 and
2, and every admitted observation strictly below one eleventh vanishes. -/
theorem short {T : ℕ} [NeZero T] (base : 32∣T) (five : Nat.Coprime 5 T)
    (eleven : Nat.Coprime 11 T) (B : ℕ) :
    ∃ p q a b : ℕ, max B 3<p ∧ p<q ∧ max B 3<a ∧ a<b ∧
      p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧ p*q≡a*b [MOD T] ∧
      (p*q)%32=17 ∧ NinthPrefixRefinement.oriented (p+q)=18 ∧ NinthPrefixRefinement.oriented (a+b)=2 ∧
      ∀ d j : ℕ, d*2∣T → 11*j<d →
        (characterSum (p*q) (j*(p*q)/d):ZMod 2)=0 ∧
        (characterSum (a*b) (j*(a*b)/d):ZMod 2)=0 := by
  let fiveUnit := ZMod.unitOfCoprime 5 five
  let root := -fiveUnit⁻¹
  let u := root.val.val
  have cop : u.Coprime T := ZMod.val_coe_unit_coprime root
  have inverse : T∣5*u+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have f : (5:ZMod T)=fiveUnit.val := (ZMod.coe_unitOfCoprime ..).symm
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero,u,ZMod.natCast_zmod_val,
      root,Units.val_neg,mul_neg,f,← Units.val_mul,mul_inv_cancel,Units.val_one,neg_add_cancel]
  obtain ⟨p,q,pg,pq,pp,qp,pc,qc⟩ := PrimeFactors.ShortPrefixFifthBit.realize 1 (11*u) (max B 3)
    (Nat.coprime_one_left _) (Nat.coprime_mul_iff_left.mpr ⟨eleven,cop⟩)
  obtain ⟨a,b,ag,ab,ap,bp,ac,bc⟩ := PrimeFactors.ShortPrefixFifthBit.realize 11 u (max B 3) eleven cop
  have pu := (by simpa only [one_mul] using pc.mul qc : p*q≡11*u [MOD T])
  have uq : u%32=19 := by have := Nat.modEq_zero_iff_dvd.mpr (base.trans inverse); change (5*u+1)%32=0 at this; omega
  have n32 : (p*q)%32=(11*u)%32 := pu.of_dvd base
  have x32 : (p+q)%32=(1+11*u)%32 := (pc.add qc).of_dvd base
  have y32 : (a+b)%32=(11+u)%32 := (ac.add bc).of_dvd base
  refine ⟨p,q,a,b,pg,pq,ag,ab,pp,qp,ap,bp,pu.trans (ac.mul bc).symm,by omega,?_,?_,?_⟩
  · simp only [NinthPrefixRefinement.oriented]; split <;> omega
  · simp only [NinthPrefixRefinement.oriented]; split <;> omega
  intro d j den cut
  constructor
  · rw [PrimeFactors.ShortPrefixFifthBit.profile pp qp pq.ne pc qc den]
    simp only [one_mul,mul_one]; ring
  · rw [PrimeFactors.ShortPrefixFifthBit.profile ap bp ab.ne ac bc den]
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr (floor_parity (((dvd_mul_right d 2).trans den).trans inverse) cut)
    rw [h,Nat.div_eq_of_lt (by omega : j*11<d),Nat.div_eq_of_lt (by omega : j<d)]
    simp

end PrimeFactors.EleventhPrefixObstruction
