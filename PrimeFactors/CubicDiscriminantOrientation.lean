import PrimeFactors.CubicDiscriminantMultiplier

/-! A signed extra reading on stationary squarefree cubic rows. -/
namespace PrimeFactors.CubicDiscriminantOrientation

open CubicDiscriminantGate CubicDiscriminantMultiplier CubicPowerPermutation CubicIrreducibleFamily
open private PrimeFactors.CubicDiscriminantGate.vandermonde from PrimeFactors.CubicDiscriminantGate
open private PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount
open private frobBase from PrimeFactors.LucasNormExactCount

theorem row_disc {n : ℕ} [NeZero n] (r : Row n) (j : ℕ) :
    disc (coefficientMap j r).1 (coefficientMap j r).2=
      disc r.1 r.2*(weight r.1 r.2 j)^2 := by
  have eq:=congrArg (Int.castRingHom (ZMod n)) (discriminant (r.1.val:ℤ) (r.2.val:ℤ) j)
  simpa only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat,map_weight,Int.coe_castRingHom,
    Int.cast_natCast,ZMod.natCast_zmod_val,coefficientMap] using eq

theorem stationary_square {n : ℕ} [NeZero n] {r : Row n} {j : ℕ}
    (unit : IsUnit (disc r.1 r.2)) (stationary : coefficientMap j r=r) :
    (weight r.1 r.2 j)^2=1 := by
  have h:=row_disc r j
  rw [stationary] at h
  exact unit.mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem signed_jacobi (r s : ℤ) (j n : ℕ) (unit : (weight r s j).gcd n=1) :
    jacobiSym (disc (CubicPartnerReadings.moment r s j) (CubicPartnerReadings.moment s r j)) n=
      jacobiSym (disc r s) n := by
  rw [discriminant,jacobiSym.mul_left,jacobiSym.sq_one' unit,mul_one]

private def vdm {K : Type*} [CommRing K] (x y z : K) := (x-y)*(x-z)*(y-z)

private theorem local_alt {p : ℕ} [Fact p.Prime] {r : Row p} {x y z : Ext p}
    (e : CubicFixedSpectra.spectrum r=CubicRootPermutation.roots x y z) (j : ℕ) :
    vdm (x^j) (y^j) (z^j)=vdm x y z*algebraMap (ZMod p) (Ext p) (weight r.1 r.2 j) := by
  obtain ⟨A,B,C⟩:=PrimeFactors.CubicRegularCoefficientCount.coefficients e
  rw [map_weight,A,B]
  exact alternant C j

/-- At the public product index, the multiplier at a prime equals the
partner multiplier times the quadratic character of the initial discriminant,
written using Euler's criterion. -/
theorem product_orientation {p : ℕ} [Fact p.Prime] (odd : p≠2) (r : Row p)
    (regular : disc r.1 r.2≠0) (j : ℕ) :
    weight r.1 r.2 (p*j)=weight r.1 r.2 j*(disc r.1 r.2)^((p-1)/2) := by
  let f:=algebraMap (ZMod p) (Ext p)
  obtain ⟨x,y,z,e,_⟩:=CubicFixedSpectra.triple r
  obtain ⟨a,b,c⟩:=PrimeFactors.CubicRegularCoefficientCount.coefficients e
  have discEq : f (disc r.1 r.2)=(vdm x y z)^2:=PrimeFactors.CubicDiscriminantGate.vandermonde a b c
  have nz : vdm x y z≠0:=by
    intro eq;have zero:=discEq.trans (show (vdm x y z)^2=0 by rw [eq];norm_num)
    exact regular ((map_eq_zero f).mp zero)
  have parity:=Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two odd)
  have decomp : p=1+2*((p-1)/2):=by omega
  have raised : vdm (x^(p*j)) (y^(p*j)) (z^(p*j))=(vdm (x^j) (y^j) (z^j))^p:=by
    rw [Nat.mul_comm p j];simp only [vdm,pow_mul,mul_pow,sub_pow_char]
  apply f.injective
  apply mul_left_cancel₀ nz
  rw [←local_alt e,raised,local_alt e,mul_pow,frobBase,map_mul,map_pow,discEq]
  rw [←pow_mul,show (vdm x y z)^p=vdm x y z*(vdm x y z)^(2*((p-1)/2)) by
    exact (congrArg (fun k : ℕ=>(vdm x y z)^k) decomp).trans (by rw [pow_add,pow_one])]
  ring

/-- A fixed orientation gives +1 for a cyclic reordering and −1 for a
transposition. Reordering the named roots covers all six permutations. -/
theorem signs {p : ℕ} [Fact p.Prime] {r : Row p} {x y z : Ext p}
    (e : CubicFixedSpectra.spectrum r=CubicRootPermutation.roots x y z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (j : ℕ) :
    ((x^j=x ∧ y^j=y ∧ z^j=z) ∨ (x^j=y ∧ y^j=z ∧ z^j=x) →
        weight r.1 r.2 j=1) ∧
      (x^j=x ∧ y^j=z ∧ z^j=y → weight r.1 r.2 j= -1) := by
  let f:=algebraMap (ZMod p) (Ext p)
  have nz : vdm x y z≠0:=mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz)
  have h:=local_alt e j
  constructor
  · intro order;apply f.injective;rw [map_one];apply mul_left_cancel₀ nz
    rw [←h,mul_one];rcases order with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw [a,b,c]
    · rw [a,b,c];unfold vdm;ring
  · rintro ⟨a,b,c⟩;apply f.injective;rw [map_neg,map_one];apply mul_left_cancel₀ nz
    rw [←h,a,b,c];unfold vdm;ring

set_option maxRecDepth 8192 in
/-- The selected row has unit discriminant and returns both original
coefficients. The signed reading is 120, congruent to −1 at 11 and +1 at 17. -/
theorem example_187 :
    let r : Row 187:=(2,-15)
    coefficientMap 187 r=r ∧ (disc r.1 r.2).val.gcd 187=1 ∧ weight r.1 r.2 187=120 ∧
      (120+1).gcd 187=11 ∧ (120-1).gcd 187=17 := by
  decide +kernel

end PrimeFactors.CubicDiscriminantOrientation
