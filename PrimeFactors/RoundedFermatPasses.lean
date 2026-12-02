import PrimeFactors.RationalFermatPassPopulation

/-! Rounding a rational multiple of an odd product gives precisely the
Fermat tests obtained from ratios of small integers. -/

namespace PrimeFactors.RoundedFermatPasses

open Finset MixedPrefixSample RationalFermatPassPopulation
open private prime_props eligible_props from PrimeFactors.SingleBasePopulation

/-- In the modular power test the small remainder replaces a potentially
very large rounded base. The denominator is a unit. -/
theorem floor_iff {n d : ℕ} (odd : Odd n) (cop : d.Coprime n) (k : ℕ) :
    (k*n/d)^(n-1) ≡ 1 [MOD n] ↔ d^(n-1) ≡ (k*n%d)^(n-1) [MOD n] := by
  let s : ZMod n := (k*n/d : ℕ)
  let r : ZMod n := (k*n%d : ℕ)
  have even : Even (n-1) := by obtain ⟨t,ht⟩ := odd; exact ⟨t,by omega⟩
  have relation : (d:ZMod n)*s = -r := by
    have eq := congrArg (Nat.cast : ℕ → ZMod n) (Nat.mod_add_div (k*n) d)
    push_cast at eq
    change r+(d:ZMod n)*s = (k:ZMod n)*(n:ZMod n) at eq
    rw [ZMod.natCast_self,mul_zero] at eq
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have powers := congrArg (·^(n-1)) relation
  simp only [mul_pow,even.neg_pow] at powers
  have unit := ((ZMod.isUnit_iff_coprime d n).mpr cop).pow (n-1)
  simp only [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  change s^(n-1) = 1 ↔ (d:ZMod n)^(n-1) = r^(n-1)
  rw [←powers]
  constructor
  · intro h; rw [h,mul_one]
  · intro h
    exact unit.mul_left_cancel (by simpa only [mul_one] using h.symm)

/-- Multiplication by the product permutes the nonzero remainders modulo
each eligible denominator. -/
private theorem find_numerator {n d b : ℕ} (cop : d.Coprime n) (bp : 0 < b) (bd : b < d) :
    ∃ k, 0 < k ∧ k < d ∧ k*n%d = b := by
  haveI : NeZero d := ⟨by omega⟩
  let u := ZMod.unitOfCoprime n cop.symm
  let z : ZMod d := (b:ZMod d)*(u⁻¹).val
  have eq : (z.val*n:ℕ) ≡ b [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,←ZMod.coe_unitOfCoprime n cop.symm]
    change ((b:ZMod d)*(u⁻¹).val)*u.val = _
    rw [mul_assoc,Units.inv_mul,mul_one]
  have rem : z.val*n%d = b := Eq.trans eq (Nat.mod_eq_of_lt bd)
  refine ⟨z.val,?_,z.val_lt,rem⟩
  apply Nat.pos_of_ne_zero
  intro zero
  simp only [zero,zero_mul,Nat.zero_mod] at rem
  exact bp.ne' rem.symm

open scoped Classical in
noncomputable def rounded (B : ℕ) := eligible.filter fun z =>
  ∃ d k : ℕ, d≤2^B ∧ 0<k ∧ k<d ∧
    (k*(z.1*z.2)/d)^(z.1*z.2-1) ≡ 1 [MOD z.1*z.2]

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes

/-- Equality of the two product populations, even if the fraction is chosen
after seeing the product. -/
theorem rounded_eq (B : ℕ) (small : 2^B ≤ X) : rounded B = witnessed B := by
  classical
  ext z
  rw [rounded,mem_filter,mem_witnessed]
  apply and_congr_right
  intro hz
  obtain ⟨pm,qm,_⟩ := eligible_props hz
  obtain ⟨pl,_,pp⟩ := prime_props pm
  obtain ⟨ql,_,qp⟩ := prime_props qm
  have two : 2 ≤ X := by decide +kernel
  have odd := (pp.odd_of_ne_two (by omega)).mul (qp.odd_of_ne_two (by omega))
  have unit {d : ℕ} (dp : 0<d) (cap : d≤2^B) : d.Coprime (z.1*z.2) :=
    Nat.Coprime.mul_right
      ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dp (by omega))).symm)
      ((qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dp (by omega))).symm)
  constructor
  · rintro ⟨d,k,cap,kp,kd,pass⟩
    have cop := unit (by omega : 0<d) cap
    have rem := Nat.mod_lt (k*(z.1*z.2)) (show 0<d by omega)
    have nz : 0<k*(z.1*z.2)%d := by
      by_contra! h
      have dvd := Nat.dvd_of_mod_eq_zero (show k*(z.1*z.2)%d=0 by omega)
      exact Nat.not_dvd_of_pos_of_lt kp kd (cop.dvd_of_dvd_mul_right dvd)
    exact ⟨d,_,nz,rem,cap,(floor_iff odd cop k).mp pass⟩
  · rintro ⟨a,b,bp,ba,cap,hit⟩
    have cop := unit (by omega : 0<a) cap
    obtain ⟨k,kp,kd,rem⟩ := find_numerator cop bp ba
    exact ⟨a,k,cap,kp,kd,(floor_iff odd cop k).mpr (rem.symm ▸ hit)⟩

theorem height256 : 2^359*(rounded 256).card < eligible.card := by
  rw [rounded_eq 256 (by decide +kernel)]
  exact RationalFermatPassPopulation.height256

end PrimeFactors.RoundedFermatPasses
