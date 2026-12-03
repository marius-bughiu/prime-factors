import PrimeFactors.CubicHasseUnitTwists

/-! Exact support of the compressed sextic twist polynomial. -/
noncomputable section
namespace PrimeFactors.CubicHasseUnitTwistDegree

open Polynomial CubicHasseCoefficient CubicHasseSextic CubicHasseUnitTwists
open scoped Polynomial
open private coeff_compressed cross from PrimeFactors.CubicHasseUnitTwists
open private choose_unit from PrimeFactors.TranslatedHasse

private theorem carry_test {q n j : ℕ} [Fact q.Prime] (short : j<q) :
    (((j+n).choose n:ℕ):ZMod q)≠0 ↔ j+n%q<q := by
  have eq := (ZMod.natCast_eq_natCast_iff ..).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=j+n) (k:=n) (p:=q))
  by_cases fit : j+n%q<q
  · have below : j%q+n%q<q := by rwa [Nat.mod_eq_of_lt short]
    rw [eq,Nat.add_mod_of_add_mod_lt below,Nat.add_div_eq_of_add_mod_lt below,
      Nat.div_eq_of_lt short,zero_add,Nat.choose_self,mul_one,Nat.mod_eq_of_lt short]
    exact iff_of_true (choose_unit fit (by omega)) fit
  · have over := Nat.add_mod_add_of_le_add_mod (a:=j) (b:=n) (c:=q)
      (by rw [Nat.mod_eq_of_lt short];omega)
    rw [Nat.mod_eq_of_lt short] at over
    rw [eq,Nat.choose_eq_zero_of_lt (by omega : (j+n)%q<n%q),zero_mul,Nat.cast_zero]
    simp [fit]

/-- Every coefficient up through the last carry-free slot is nonzero. -/
theorem support {q a k : ℕ} [Fact q.Prime] (short : 3*a+2<q) :
    (compressed a (1:ZMod q)).coeff k≠0 ↔
      k≤a ∧ 3*k+2+(6*a+4)%q<q := by
  by_cases le : k≤a
  · rw [coeff_compressed,cross,shift,hasseDeriv_coeff,coefficient,
      if_pos (by omega : 3∣3*k+2+2*(3*a+2)),one_pow,one_mul]
    have second : ((((3*a+2).choose ((3*k+2+2*(3*a+2))/3)):ℕ):ZMod q)≠0 :=
      choose_unit short (by omega)
    rw [mul_ne_zero_iff,and_iff_left second,carry_test (by omega : 3*k+2<q),
      show 2*(3*a+2)=6*a+4 by omega,and_iff_right le]
  · have z : (compressed a (1:ZMod q)).coeff k=0 := by
      simp [compressed,finset_sum_coeff,coeff_monomial,Nat.lt_succ_iff,le]
    simp [le,z]

/-- The actual compressed degree depends on the distance from the nearest
characteristic carry as well as the exponent. -/
theorem degree_exact {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) :
    (compressed a (1:ZMod q)).natDegree=min a ((q-3-(p-1)%q)/3) := by
  let d := min a ((q-3-(p-1)%q)/3)
  have f : p-1=6*a+4 := by omega
  have fit : 2+(p-1)%q<q := by
    rcases lt_or_ge (p-1) q with lt|ge
    · rw [Nat.mod_eq_of_lt lt];omega
    · rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (by omega)];omega
  have upper : (compressed a (1:ZMod q)).natDegree≤d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k gt
    by_contra nz
    have active := (support band).mp nz
    rw [←f] at active
    dsimp [d] at gt
    omega
  have active := (support (k:=d) band).mpr (by
    dsimp [d]
    rw [←f]
    omega)
  exact upper.antisymm (le_natDegree_of_ne_zero active)

/-- Finite upper bound for the actual bad units, including near-carry cases. -/
theorem parameter_bound {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) :
    (bad q a).card ≤ min a ((q-3-(p-1)%q)/3) :=
  (bad_le_degree hp split band).trans_eq (degree_exact hp split band)

end PrimeFactors.CubicHasseUnitTwistDegree
