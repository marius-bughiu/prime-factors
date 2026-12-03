import PrimeFactors.CubicHasseSeparation
import PrimeFactors.CubicHasseUnitTwists

/-! Counting unit twists of the actual central reading on the full product. -/
noncomputable section
namespace PrimeFactors.CubicHasseUnitTwistsCRT

open Finset Polynomial CubicHasseCoefficient CubicHasseSeparation CubicHasseSextic CubicHasseUnitTwists
open scoped Polynomial Classical
open private deg survives from PrimeFactors.CubicHasseSextic

/-- All unit constants whose supplied integer reading fails to separate the two local factors. -/
def failures (p q : ℕ) [NeZero (p*q)] : Finset (ZMod (p*q))ˣ :=
  univ.filter fun b => (p*q).gcd (reading (model (((b:ZMod (p*q)).val:ℕ):ℤ)) (p*q) 1).natAbs≠p

private theorem maps_model (b : ℤ) (p : ℕ) :
    reduction (model b) p=model (b:ZMod p) := by
  simp [reduction,model]

/-- Every bad unit at q has exactly p−1 lifts among all unit constants. -/
theorem exact_failures {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) : (failures p q).card=(p-1)*(bad q a).card := by
  let k := (q-1)/2
  have qp : q.Prime := Fact.out
  have qo : q≠2 := by omega
  have hk : q=2*k+1 := by have := qp.odd_of_ne_two qo; dsimp [k]; obtain ⟨l,e⟩:=this; omega
  have h : p=2*(3*a+2)+1 := by omega
  have diff : p≠q := by omega
  have co:=(Nat.coprime_primes (Fact.out : p.Prime) qp).mpr diff
  let e := (Units.mapEquiv (ZMod.chineseRemainder co).toMulEquiv).trans MulEquiv.prodUnits
  have eq : (failures p q).map e.toEquiv.toEmbedding=univ×ˢ(bad q a) := by
    ext z
    obtain ⟨b,rfl⟩:=e.surjective z
    let B : ℤ := (b:ZMod (p*q)).val
    have vals := congrArg (ZMod.chineseRemainder co) (ZMod.natCast_zmod_val (b:ZMod (p*q)))
    rw [map_natCast] at vals
    have bq : (B:ZMod q)=((e b).2:ZMod q) := by
      simp only [B,Int.cast_natCast]
      exact congrArg Prod.snd vals
    have inert : ((reduction (model B) p)^(3*a+2)).coeff (2*(3*a+2))=0 := by
      rw [maps_model,coefficient,if_neg (by omega)]
    have ordinary : ((reduction (model B) q)^k).coeff (2*k)≠0 := by
      rw [maps_model,bq,survives (by omega : k<q) (e b).2.ne_zero]
      omega
    have read := readout h hk diff (deg B) inert ordinary (1:ℤ)
    rw [maps_model,bq,Int.cast_one,shift_eval] at read
    rw [mem_map_equiv,show e.toEquiv.symm (e b)=b from e.symm_apply_apply b,mem_product]
    simp only [failures,bad,mem_filter,mem_univ,true_and]
    change ¬(p*q).gcd (reading (model B) (p*q) 1).natAbs=p ↔ _
    exact (not_congr read).trans not_not
  have count:=congrArg card eq
  simpa only [card_map,card_product,card_univ,ZMod.card_units] using count

/-- Counts of failures among (p−1)(q−1) equally likely unit constants.
Floors account for the two initial zero translation coefficients. -/
theorem counts {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) :
    (failures p q).card ≤ (p-1)*((if p<q then q-6 else 2*q-6)/9) := by
  rw [exact_failures hp split]
  apply Nat.mul_le_mul_left
  have b := bad_bound hp split band
  split_ifs at b ⊢ <;> omega

end PrimeFactors.CubicHasseUnitTwistsCRT
