import PrimeFactors.TripledDyadicPrefix

/-! Normalize sign and order once at an entire dyadic grid, retaining
both the public product and all prefix parities at its denominator. -/

namespace PrimeFactors.NinthPrefixNormalization

open TripledDyadicPrefix
open private PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor
  PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

private theorem neg_prod {m p q u v : ℕ} (pu : m∣p+u) (qv : m∣q+v) :
    p*q≡u*v [MOD m] := by
  have neg {x y : ℕ} (h : m∣x+y) : (x:ZMod m)=-(y:ZMod m) := by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,←Nat.cast_zero (R:=ZMod m)]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.modEq_zero_iff_dvd.mpr h)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_mul,neg pu,neg qv,neg_mul_neg]

private theorem neg_raw {H p q u v : ℕ} (pos : 0<H) (pc : H.Coprime p) (qc : H.Coprime q)
    (pu : H*2∣p+u) (qv : H*2∣q+v) (j : ℕ) : raw j H p q=raw j H u v := by
  change j*(p*q)/H+j*p/H+j*q/H≡j*(u*v)/H+j*u/H+j*v/H [MOD 2]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (neg_prod pu qv) j]
  have f:=PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor pos pc pu j
  have g:=PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor pos qc qv j
  linear_combination f - g + CharTwo.add_self_eq_zero ((j*q/H:ℕ):ZMod 2) -
    CharTwo.add_self_eq_zero ((j*u/H:ℕ):ZMod 2)

private def reflected (m p : ℕ) := m-p%m

private theorem reflected_dvd {m : ℕ} (pos : 0<m) (p : ℕ) : m∣p+reflected m p := by
  refine ⟨p/m+1,?_⟩
  have h:=Nat.mod_add_div p m
  have le: p%m≤m:=(Nat.mod_lt _ pos).le
  dsimp [reflected]
  rw [Nat.mul_succ]
  omega

/-- The four choices at modulus 64 give normalized representatives at the
full width H. The equality of the raw parity is simultaneous for all j. -/
theorem normalize {H p q x y : ℕ} (pos : 0<H) (base : 64∣H) (pc : H.Coprime p) (qc : H.Coprime q)
    (xl : 0<x) (xh : x<64) (yl : 0<y) (yh : y<64)
    (rep : ((p%64=x ∧ q%64=y) ∨ (p%64=y ∧ q%64=x)) ∨
           ((p%64=64-x ∧ q%64=64-y) ∨ (p%64=64-y ∧ q%64=64-x))) :
    ∃ u v, u%64=x ∧ v%64=y ∧ u*v≡p*q [MOD H] ∧ ∀ j,raw j H u v=raw j H p q := by
  have swap (u v j : ℕ) : raw j H v u=raw j H u v := by
    simp only [raw,Nat.mul_comm v u]; congr 1; omega
  rcases rep with positive|negative
  · rcases positive with ⟨a,b⟩|⟨b,a⟩
    · exact ⟨p,q,a,b,.rfl,fun _=>rfl⟩
    · exact ⟨q,p,a,b,by rw [Nat.mul_comm],swap p q⟩
  · let m:=H*2
    let u:=reflected m p
    let v:=reflected m q
    have md : H∣m := dvd_mul_right ..
    have pu : m∣p+u := reflected_dvd (by dsimp [m]; omega) p
    have qv : m∣q+v := reflected_dvd (by dsimp [m]; omega) q
    have nz {a b z : ℕ} (ha : 0<z) (hb : z<64) (sum : m∣a+b) (eq : a%64=64-z) : b%64=z := by
      have mod:=Nat.modEq_zero_iff_dvd.mpr ((base.trans md).trans sum)
      change (a+b)%64=0%64 at mod
      omega
    have prod:=(neg_prod pu qv).symm.of_dvd md
    have rawEq (j : ℕ) := (neg_raw pos pc qc pu qv j).symm
    rcases negative with ⟨a,b⟩|⟨b,a⟩
    · exact ⟨u,v,nz xl xh pu a,nz yl yh qv b,prod,rawEq⟩
    · exact ⟨v,u,nz xl xh qv a,nz yl yh pu b,by simpa only [Nat.mul_comm v u] using prod,
        fun j=>(swap u v j).trans (rawEq j)⟩

end PrimeFactors.NinthPrefixNormalization
