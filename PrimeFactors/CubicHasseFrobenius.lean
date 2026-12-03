import PrimeFactors.CubicHasseCoefficient

/-! Frobenius describes the whole translation polynomial, including the
spacing of its exponents before evaluation in a finite residue field. -/
noncomputable section
namespace PrimeFactors.CubicHasseFrobenius
open Polynomial CubicHasseCoefficient
open scoped Polynomial
open private extract from PrimeFactors.TranslatedHasse
open private power_degree from PrimeFactors.CubicHasseCoefficient
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_shift (f : R→+*S) (F : R[X]) (k : ℕ) :
    (shift F k).map f=shift (F.map f) k := by
  ext j
  simp only [shift,coeff_map,hasseDeriv_coeff,←Polynomial.map_pow,map_mul,map_natCast]

private theorem symbolic_value (F : R[X]) (k : ℕ) :
    value (F.map C) k (X : R[X])=shift F k := by
  rw [←shift_eval,←map_shift,eval_map,eval₂_C_X]

/-- The factor on the right is a p-th power in the polynomial ring.
Reducing its argument to a field element before this step loses the
information about the exponents. -/
theorem polynomial_product {p h : ℕ} [Fact p.Prime] (hp : p=2*h+1)
    {F : (ZMod p)[X]} (deg : F.natDegree≤3) (k : ℕ) :
    shift F (h+p*k)=C ((F^h).coeff (2*h))*(shift F k)^p := by
  let K := ZMod p
  let G := (F.map (C : K→+*K[X])).comp (X+C (X:K[X]))
  have dn : G.natDegree≤3 := by
    have dg : (F.map (C : K→+*K[X])).natDegree≤3:=natDegree_map_le.trans deg
    have dx : (X+C (X:K[X])).natDegree≤1:=by compute_degree
    exact natDegree_comp_le.trans ((Nat.mul_le_mul dg dx).trans (by decide))
  have central (i : ℕ) : (G^i).coeff (2*i)=shift F i := symbolic_value F i
  rw [←central,show 2*(h+p*k)=2*h+p*(2*k) by ring,pow_add,mul_comm p k,pow_mul,
    ←Polynomial.expand_char (R:=K[X]) p,Polynomial.map_expand,extract hp _ _ (power_degree dn h),
    coeff_map,frobenius_def,central,central,own_constant hp deg]

end PrimeFactors.CubicHasseFrobenius
