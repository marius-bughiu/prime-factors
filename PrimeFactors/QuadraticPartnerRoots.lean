import PrimeFactors.StationaryRadixLimit
import Mathlib.NumberTheory.ArithmeticFunction

/-! # Divisor-count bound for a unit square congruence at any positive modulus -/

namespace PrimeFactors.QuadraticPartnerRoots

open Finset StationaryRadixLimit
open private PrimeFactors.StationaryRadixLimit.roots_product
  PrimeFactors.StationaryRadixLimit.roots_two PrimeFactors.StationaryRadixLimit.roots_odd_prime_power
  from PrimeFactors.StationaryRadixLimit

/-- At the dyadic factor the four roots can occur only when its exponent
is at least three. Consequently the local divisor count pays for all roots. -/
theorem unity {d : ℕ} (dp : 0<d) : Nat.card (Roots d)≤d.divisors.card := by
  revert dp
  induction d using Nat.recOnPosPrimePosCoprime with
  | h0=>omega
  | h1=>intro _; have h:=roots_factor_bound (R:=1) (by decide); simpa using h
  | hp p k hp kp=>
    intro _
    have count : (p^k).divisors.card=k+1 := by rw [Nat.divisors_prime_pow hp,card_map,card_range]
    rw [count]
    by_cases two : p=2
    · subst p
      by_cases large : 3≤k
      · exact (PrimeFactors.StationaryRadixLimit.roots_two k).trans (by omega)
      · have cases : k=1 ∨ k=2 := by omega
        rcases cases with rfl|rfl <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne'
      exact (PrimeFactors.StationaryRadixLimit.roots_odd_prime_power hp two).trans (by omega)
  | h a b ap bp cop ihA ihB=>
    intro _
    haveI : NeZero a:=⟨by omega⟩
    haveI : NeZero b:=⟨by omega⟩
    rw [cop.card_divisors_mul]
    exact (PrimeFactors.StationaryRadixLimit.roots_product cop).trans (Nat.mul_le_mul (ihA (by omega)) (ihB (by omega)))

/-- All square roots of a fixed unit target inject into the roots of unity
after division by any one root. The empty case is included. -/
theorem any_unit {d : ℕ} (dp : 0<d) (u : (ZMod d)ˣ) :
    ((range d).filter fun a : ℕ=>(a:ZMod d)^2=u.val).card≤d.divisors.card := by
  classical
  haveI : NeZero d:=⟨dp.ne'⟩
  let S:=(range d).filter fun a : ℕ=>(a:ZMod d)^2=u.val
  change S.card≤_
  by_cases full : S.Nonempty
  · obtain ⟨a,ha⟩:=full
    have unit (v:S) : IsUnit (v.val:ZMod d) := by
      apply (isUnit_pow_iff (n:=2) (by decide)).mp
      rw [(mem_filter.mp v.property).2]; exact u.isUnit
    let base (v:S): (ZMod d)ˣ:=(unit v).unit
    have square (v:S) : (base v)^2=u := Units.ext (by
      change ((base v).val)^2=u.val
      simpa only [base,IsUnit.unit_spec] using (mem_filter.mp v.property).2)
    let encode (v:S) : Roots d:=⟨base v / base ⟨a,ha⟩,by simp [div_pow,square]⟩
    have inj : Function.Injective encode := by
      intro v w eq
      have eql : base v/base ⟨a,ha⟩=base w/base ⟨a,ha⟩:=congrArg Subtype.val eq
      have lift : base v=base w:=by simpa using congrArg (fun z=>z*base ⟨a,ha⟩) eql
      have nat : (v.val:ZMod d)=w.val:=by simpa only [base,IsUnit.unit_spec] using congrArg Units.val lift
      exact Subtype.ext (((ZMod.natCast_eq_natCast_iff ..).mp nat).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp v.property).1) (mem_range.mp (mem_filter.mp w.property).1))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      (Nat.card_le_card_of_injective encode inj).trans (unity dp)
  · rw [not_nonempty_iff_eq_empty.mp full,card_empty]; exact Nat.zero_le _

/-- Residues of the other prime. The Boolean names the sign in N² ± 1,
so the plus exponent tests for a square equal to minus one. -/
noncomputable def lanes (d : ℕ) (plus : Bool) :=
  (range d).filter fun a=>if plus then (a^2+1)%d=0 else a^2%d=1%d

theorem lanes_card {d : ℕ} (dp : 0<d) (plus : Bool) : (lanes d plus).card≤d.divisors.card := by
  let target : (ZMod d)ˣ:=if plus then -1 else 1
  have eq : lanes d plus=(range d).filter fun a : ℕ=>(a:ZMod d)^2=target.val := by
    ext a
    simp only [lanes,mem_filter]
    apply and_congr_right; intro _
    cases plus with
    | false=>simpa only [Bool.false_eq_true,if_false,target,Units.val_one,←Nat.cast_pow,Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff (a^2) 1 d).symm
    | true=>
      change (a^2+1)%d=0 ↔ (a:ZMod d)^2= -1
      rw [←Nat.dvd_iff_mod_eq_zero,←ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      exact add_eq_zero_iff_eq_neg
  rw [eq]; exact any_unit dp target

/-- Substituting p≡1 shows that a common divisor imposes the announced
partner congruence. Positivity avoids truncation in the minus exponent. -/
theorem partner {p q d : ℕ} (hp : 0<p) (hq : 0<q) (dp : 0<d) (plus : Bool)
    (divP : d∣p-1) (divE : d∣if plus then (p*q)^2+1 else (p*q)^2-1) : q%d∈lanes d plus := by
  have p1 : p≡1 [MOD d] := by
    simpa only [Nat.sub_add_cancel hp,zero_add] using (Nat.modEq_zero_iff_dvd.mpr divP).add_right 1
  have same : (p*q)^2≡q^2 [MOD d] := by simpa only [one_mul] using (p1.mul_right q).pow 2
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ dp),?_⟩
  cases plus with
  | true=>
    change ((q%d)^2+1)%d=0
    exact (((Nat.mod_modEq q d).pow 2).add_right 1 |>.trans (same.add_right 1).symm).trans
      (Nat.modEq_zero_iff_dvd.mpr divE)
  | false=>
    change d∣(p*q)^2-1 at divE
    have pp : 1≤(p*q)^2:=pow_pos (Nat.mul_pos hp hq) _
    have one : (p*q)^2≡1 [MOD d] := by
      simpa only [Nat.sub_add_cancel pp,zero_add] using (Nat.modEq_zero_iff_dvd.mpr divE).add_right 1
    exact ((Nat.mod_modEq q d).pow 2).trans (same.symm.trans one)

end PrimeFactors.QuadraticPartnerRoots
