import PrimeFactors.CubicHassePairedTwists
import PrimeFactors.CubicHasseSeparation

/-! A bounded exact counterexample to always using the public twists ±1. -/
namespace PrimeFactors.CubicHassePairedTwistsControl
open Finset Polynomial CubicHasseCoefficient CubicHasseSextic CubicHasseUnitTwists
open CubicHasseSeparation
open private coeff_compressed cross from PrimeFactors.CubicHasseUnitTwists
open private local_read from PrimeFactors.CubicHasseSeparation
open private survives from PrimeFactors.CubicHasseSextic

private def entry (a k : ℕ) :=
  Nat.fast_choose (3*k+6*a+6) (3*k+2)*Nat.fast_choose (3*a+2) (a-k)

private theorem entry_eq {q a k : ℕ} [Fact q.Prime] (le : k≤a) :
    (entry a k:ZMod q)=(compressed a (1:ZMod q)).coeff k := by
  rw [coeff_compressed,cross,shift,hasseDeriv_coeff,coefficient,
    if_pos (by omega : 3∣3*k+2+2*(3*a+2)),one_pow,one_mul]
  have sym:=Nat.choose_symm_of_eq_add (n:=3*k+6*a+6) (a:=3*k+2) (b:=2*(3*a+2)) (by omega)
  have ys:=Nat.choose_symm_of_eq_add (n:=3*a+2) (a:=a-k) (b:=(3*k+2+2*(3*a+2))/3) (by omega)
  simp only [entry,Nat.cast_mul,←Nat.choose_eq_fast_choose,sym,ys,show 3*k+2+2*(3*a+2)=3*k+6*a+6 by omega]

private def folded (q a x : ℕ) : ℕ→ℕ
  | 0=>entry a 0%q
  | j+1=>(folded q a x j+(entry a (j+1)%q)*(x^(j+1)%q))%q

private theorem folded_eq {q a : ℕ} [Fact q.Prime] (x j : ℕ) (le : j≤a) :
    (folded q a x j:ZMod q)=∑i∈range (j+1),(compressed a (1:ZMod q)).coeff i*(x:ZMod q)^i := by
  induction j with
  | zero=>simp [folded,entry_eq (Nat.zero_le a)]
  | succ j ih=>
    rw [folded,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,ZMod.natCast_mod,
      Nat.cast_pow,entry_eq le,ih (by omega),sum_range_succ _ (j+1)]

private instance prime2351 : Fact (Nat.Prime 2351):=⟨by norm_num1⟩
private instance prime1321 : Fact (Nat.Prime 1321):=⟨by norm_num1⟩

private theorem eval_eq (x : ℕ) : (compressed 391 (1:ZMod 1321)).eval (x:ZMod 1321)=(folded 1321 391 x 96:ZMod 1321) := by
  have d : (compressed 391 (1:ZMod 1321)).natDegree=96:=
    CubicHasseUnitTwistDegree.degree_exact (p:=2351) (q:=1321) (a:=391) (by decide) (by decide) (by decide)
  rw [eval_eq_sum_range,d,folded_eq x 96 (by decide)]

set_option maxRecDepth 8192 in
private theorem numerics : folded 1321 391 1 96=0 ∧ folded 1321 391 1320 96=0 := by
  decide +kernel

theorem two_cross_zeros : value (model (1:ZMod 1321)) 1175 1=0 ∧
    value (model (-1:ZMod 1321)) 1175 1=0 := by
  have plus:=eval_eq 1
  have minus:=eval_eq 1320
  rw [numerics.1] at plus;rw [numerics.2] at minus
  have neg : (1320:ZMod 1321) = -1:=by decide +kernel
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at plus minus
  rw [neg] at minus
  change value (model (1:ZMod 1321)) (3*391+2) 1=0 ∧ value (model (-1:ZMod 1321)) (3*391+2) 1=0
  rw [reciprocal 391 one_ne_zero,reciprocal 391 (neg_ne_zero.mpr one_ne_zero)]
  simp [plus,minus]

theorem two_zero_readings (b : ℤ) (choice : b=1 ∨ b= -1) :
    reading (model b) (2351*1321) 1 ≡ 0 [ZMOD (2351:ℤ)*1321] := by
  let z:=reading (model b) (2351*1321) 1
  have deg : (model b).natDegree≤3:=by unfold model;compute_degree
  have cast (l : ℕ) : reduction (model b) l=model (b:ZMod l):=by simp [reduction,model]
  have atp : (z:ZMod 2351)=0:=by
    dsimp only [z];rw [local_read (h:=1175) (k:=660) (by decide) (by decide) deg,cast,
      coefficient,if_neg (by decide),zero_mul]
  have atq : (z:ZMod 1321)=0:=by
    dsimp only [z];rw [Nat.mul_comm 2351 1321,local_read (h:=660) (k:=1175) (by decide) (by decide) deg,
      cast,Int.cast_one,shift_eval]
    rcases choice with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,two_cross_zeros.1,two_cross_zeros.2,mul_zero]
  apply (Int.modEq_and_modEq_iff_modEq_mul (m:=2351) (n:=1321) (by decide)).mp
  exact ⟨(ZMod.intCast_eq_intCast_iff ..).mp (by simpa using atp),
    (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using atq)⟩

set_option maxRecDepth 8192 in
private theorem third_value : folded 1321 391 661 96=72 := by decide +kernel

/-- At the same input a third constant does separate the prime factors. -/
theorem third_separates : (2351*1321).gcd (reading (model (2:ℤ)) (2351*1321) 1).natAbs=2351 := by
  have inv : (2:ZMod 1321)⁻¹=661:=by
    have mul : (2:ZMod 1321)*661=1:=by decide +kernel
    rw [←inv_mul_cancel_left₀ (by decide : (2:ZMod 1321)≠0) (661:ZMod 1321),mul,mul_one]
  have v:=eval_eq 661
  rw [third_value] at v
  have c (l : ℕ) : reduction (model (2:ℤ)) l=model (2:ZMod l):=by
    simp [reduction,model];exact (Polynomial.C_eq_natCast 2).symm
  have z : ((reduction (model (2:ℤ)) 2351)^1175).coeff (2*1175)=0 := by
    rw [c,coefficient,if_neg (by decide)]
  have non : ((reduction (model (2:ℤ)) 1321)^660).coeff (2*660)≠0:=by
    rw [c,survives (by decide : 660<1321) (by decide : (2:ZMod 1321)≠0)]
    decide
  rw [readout (h:=1175) (k:=660) (by decide) (by decide) (by decide) (by unfold model;compute_degree)
    z non,c,Int.cast_one,shift_eval]
  change value (model (2:ZMod 1321)) (3*391+2) 1≠0
  rw [reciprocal 391 (by decide : (2:ZMod 1321)≠0),inv]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by rw [show (661:ZMod 1321)=((661:ℕ):ZMod 1321) by rfl,v];decide)

end PrimeFactors.CubicHassePairedTwistsControl
