import PrimeFactors.NinthPrefixEightBits

/-! # Four fixed dyadic prefixes for the oriented sum modulo 256

The numerators 1, 2, 3, 5 at denominator 32 distinguish the five oriented
unordered modular pairs for each admissible public product modulo 32. One
oriented factor residue gives the sum at the larger public precision. -/

namespace PrimeFactors.ThirtySecondSumMenu

open JacobiEighthParity
open NinthPrefixRefinement (raw)
open private PrimeFactors.TripledDyadicPrefix.signed PrimeFactors.TripledDyadicPrefix.residual from PrimeFactors.TripledDyadicPrefix

/-- Pack the four parities in the order of numerators 1, 2, 3, 5 over 32. -/
def code (p q : ℕ) := raw 32 p q 1+2*raw 32 p q 2+4*raw 32 p q 3+8*raw 32 p q 5

/-- Residue modulo 32 of the sign of an odd factor that is one modulo four. -/
def orientFactor (p : ℕ) := if p%4=1 then p%32 else (32-p%32)%32

/-- The smaller oriented factor residue. The zero word has representative
one in every eligible public class. -/
def representative : ℕ → ℕ → ℕ
  | 1, 1 => 21
  | 1, 4 => 5
  | 1, 13 => 17
  | 1, 15 => 9
  | 9, 5 => 13
  | 9, 8 => 29
  | 9, 9 => 17
  | 9, 11 => 5
  | 17, 4 => 5
  | 17, 6 => 9
  | 17, 11 => 25
  | 17, 12 => 13
  | 25, 1 => 13
  | 25, 4 => 9
  | 25, 7 => 21
  | 25, 10 => 5
  | _,_ => 1

private def inverse : ℕ → ℕ
  | 5 => 205 | 9 => 57 | 13 => 197 | 17 => 241 | 21 => 61 | 25 => 41 | 29 => 53 | _ => 1

/-- The difference between the signed sum and product. Every allowed
representative is one modulo four, so six product bits suffice here. -/
private def offset (n w : ℕ) :=
  let a:=representative (n%32) w
  (a+(inverse a-1)*(n%64))%256

def value (n w : ℕ) := (n+offset n w)%256

private theorem table : ∀ a : Fin 64,∀ i : Fin 8,
    let b:=a.val%8+8*i.val
    let n:=a.val*b
    let w:=code a.val b
    n%8=1 → representative (n%32) w=min (orientFactor a.val) (orientFactor b) ∧
      ((PrimeFactors.TripledDyadicPrefix.signed (a.val+b)-(n:ℤ))%256).toNat=offset n w := by decide +kernel

private theorem certificate {p q : ℕ} (one : (p*q)%8=1) :
    representative ((p*q)%32) (code p q)=min (orientFactor p) (orientFactor q) ∧
    ((PrimeFactors.TripledDyadicPrefix.signed (p+q)-(p*q:ℕ))%256).toNat=offset (p*q) (code p q) := by
  let a : Fin 64 := ⟨p%64,Nat.mod_lt _ (by decide)⟩
  let b:=q%64
  let i : Fin 8 := ⟨b/8,by dsimp [b]; omega⟩
  have low_table : ∀ x y : Fin 8,(x.val*y.val)%8=1 → x.val=y.val := by decide +kernel
  have low:=low_table ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩ ((Nat.mul_mod ..).symm.trans one)
  have rev : a.val%8+8*i.val=b := by dsimp [a,b,i]; dsimp only at low; omega
  have prod : (p*q)%64=(a.val*b)%64 := Nat.mul_mod ..
  have n32 : (p*q)%32=(a.val*b)%32 := by omega
  have ok : (a.val*b)%8=1 := by omega
  have t:=table a i
  dsimp only at t
  rw [rev] at t
  obtain ⟨r,z⟩:=t ok
  have orr (x : ℕ) : orientFactor x=orientFactor (x%64) := by
    simp only [orientFactor,Nat.mod_mod_of_dvd _ (by decide : 4∣64),Nat.mod_mod_of_dvd _ (by decide : 32∣64)]
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have odd (x : ℕ) (o : Odd x) : Odd (x%64) := Nat.odd_iff.mpr
    ((Nat.mod_mod_of_dvd x (by decide : 2∣64)).trans (Nat.odd_iff.mp o))
  have term (j : ℕ) : raw 32 p q j=raw 32 a.val b j := by
    have big:=DyadicParityLaneCollapse.reduce_factors (by decide : 0<32) (by decide) po qo j
    have small:=DyadicParityLaneCollapse.reduce_factors (by decide : 0<32) (by decide) (odd p po) (odd q qo) j
    simp only [Nat.mod_mod_of_dvd _ (by decide : 32∣64)] at small
    exact big.trans small.symm
  have word : code p q=code a.val b := by simp only [code,term]
  have red:=congrArg Int.toNat (PrimeFactors.TripledDyadicPrefix.residual p q one)
  exact ⟨by rw [n32,word,orr p,orr q]; exact r,red.trans (by simpa only [offset,←n32,←prod,←word] using z)⟩

/-- The observed word identifies an oriented factor residue modulo 32. -/
theorem factor_residue {p q : ℕ} (one : (p*q)%8=1) :
    representative ((p*q)%32) (code p q)=min (orientFactor p) (orientFactor q) := (certificate one).1

/-- The four parities and public remainder give the oriented sum directly. -/
theorem decode {p q : ℕ} (one : (p*q)%8=1) :
    TripledDyadicPrefix.oriented (p+q)=value ((p*q)%256) (code p q) := by
  have z:=(certificate one).2
  unfold value
  have low : offset ((p*q)%256) (code p q)=offset (p*q) (code p q) := by
    simp only [offset,Nat.mod_mod_of_dvd _ (by decide : 32∣256),Nat.mod_mod_of_dvd _ (by decide : 64∣256)]
  rw [low,←z]
  dsimp only [TripledDyadicPrefix.oriented]
  omega

/-- Pack the four actual inclusive character-sum parities of the product. -/
noncomputable def measuredWord (N : ℕ) : ℕ :=
  let bit (i : ℕ) := (characterSum N (i*N/32):ZMod 2).val
  bit 1+2*bit 2+4*bit 3+8*bit 5

theorem measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    TripledDyadicPrefix.oriented (p+q)=value ((p*q)%256) (measuredWord (p*q)) := by
  have bit (j : ℕ) (bound : j<32) : (characterSum (p*q) (j*(p*q)/32):ZMod 2).val=raw 32 p q j := by
    rw [TripledDyadicPrefix.actual pp qp ne bound,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [decode one]
  simp only [code,measuredWord,bit 1 (by decide),bit 2 (by decide),bit 3 (by decide),bit 5 (by decide)]

/-- All proper width-16 prefixes can agree on actual prime products whose
public remainders agree modulo 256 and whose oriented sums differ. -/
theorem width_sixteen : (13*197)%256=(277*61)%256 ∧
    TripledDyadicPrefix.oriented (13+197)=210 ∧ TripledDyadicPrefix.oriented (277+61)=82 ∧
    ∀ j<16,(characterSum (13*197) (j*(13*197)/16):ZMod 2)=(characterSum (277*61) (j*(277*61)/16):ZMod 2) := by
  have table16 : ∀ j : Fin 16,raw 16 13 197 j=raw 16 277 61 j := by decide +kernel
  refine ⟨by decide,by decide,by decide,?_⟩
  intro j limit
  rw [TripledDyadicPrefix.actual (p:=13) (q:=197) (by norm_num) (by norm_num) (by decide) limit,
    TripledDyadicPrefix.actual (p:=277) (q:=61) (by norm_num) (by norm_num) (by decide) limit]
  exact congrArg (fun t : ℕ=>(t:ZMod 2)) (table16 ⟨j,limit⟩)

end PrimeFactors.ThirtySecondSumMenu
