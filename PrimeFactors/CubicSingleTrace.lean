import PrimeFactors.CubicRootPermutation
import PrimeFactors.CubicIrreducibleFamily
import PrimeFactors.CubicPartnerReadings

/-! A shared forward trace fixes the entire norm-one cubic exactly when the
two cubics share a root. Inverse pairs give a positive case. Irreducible
cubics cannot be reciprocal, and opposite Frobenius powers fail the first
trace alone. -/
namespace PrimeFactors.CubicSingleTrace

open CubicRootPermutation
open scoped Classical
open private degree from PrimeFactors.CubicIrreducibleFamily
open private pairs from PrimeFactors.CubicRootPermutation
variable {K : Type*} [Field K]

def eval (A B x : K) := x^3-A*x^2+B*x-1

/-- The product formula for the resultant of two monic cubics with equal
forward traces and norm one. The reciprocal traces are B and B'. -/
theorem evaluation_product {a b c : K} (one : a*b*c=1) (B' : K) :
    let A:=a+b+c
    let B:=a*b+a*c+b*c
    eval A B' a*eval A B' b*eval A B' c=(B'-B)^3 := by
  dsimp only [eval]
  have at_a : a^3-(a+b+c)*a^2+B'*a-1=(B'-(a*b+a*c+b*c))*a := by linear_combination one
  have at_b : b^3-(a+b+c)*b^2+B'*b-1=(B'-(a*b+a*c+b*c))*b := by linear_combination one
  have at_c : c^3-(a+b+c)*c^2+B'*c-1=(B'-(a*b+a*c+b*c))*c := by linear_combination one
  rw [at_a,at_b,at_c]
  linear_combination (B'-(a*b+a*c+b*c))^3*one

/-- This includes multisets with repeated roots, in any characteristic. -/
theorem inverse_iff_shared {a b c x y z : K} (one : a*b*c=1) (one' : x*y*z=1)
    (trace : x+y+z=a+b+c) :
    x⁻¹+y⁻¹+z⁻¹=a⁻¹+b⁻¹+c⁻¹ ↔ ∃w,w∈roots a b c ∧ w∈roots x y z := by
  constructor
  · intro inv
    have eq:=(coefficients_iff one one').mp ⟨trace,inv⟩
    exact ⟨a,by simp [roots],eq ▸ (by simp [roots])⟩
  · rintro ⟨w,old,new⟩
    have at_root {a b c w : K} (one : a*b*c=1) (mem : w∈roots a b c) :
        eval (a+b+c) (a*b+a*c+b*c) w=0 ∧ w≠0 := by
      simp only [roots,Multiset.mem_add,Multiset.mem_singleton] at mem
      rcases mem with (rfl|rfl)|rfl <;> constructor
      all_goals first | (unfold eval;linear_combination one) | (rintro rfl;simp at one)
    obtain ⟨h,nz⟩:=at_root one old
    have j:=(at_root one' new).1
    rw [trace] at j
    rw [pairs one,pairs one']
    apply mul_right_cancel₀ nz
    dsimp only [eval] at h j
    linear_combination j-h

/-- A norm-one cubic is reciprocal precisely when it contains 1. -/
theorem reciprocal_iff_one {a b c : K} (norm : a*b*c=1) :
    a+b+c=a⁻¹+b⁻¹+c⁻¹ ↔ 1∈roots a b c := by
  rw [pairs norm]
  have fac : (a-1)*(b-1)*(c-1)=(a+b+c)-(a*b+a*c+b*c) := by linear_combination norm
  rw [←sub_eq_zero,←fac]
  simp only [mul_eq_zero,sub_eq_zero,roots,Multiset.mem_add,Multiset.mem_singleton]
  tauto

/-- Every positive-power test on a reciprocal input needs just the
ordinary trace, since the root 1 persists under every power. -/
theorem reciprocal_suffices {a b c : K} (one : a*b*c=1)
    (recip : a+b+c=a⁻¹+b⁻¹+c⁻¹) (q : ℕ) :
    a^q+b^q+c^q=a+b+c ↔ roots (a^q) (b^q) (c^q)=roots a b c := by
  have norm : a^q*b^q*c^q=1:=by rw [←mul_pow,←mul_pow,one,one_pow]
  rw [←coefficients_iff one norm]
  refine ⟨fun h=>⟨h,(inverse_iff_shared one norm h).mpr ?_⟩,And.left⟩
  have m:=(reciprocal_iff_one one).mp recip
  refine ⟨1,m,?_⟩
  simp only [roots,Multiset.mem_add,Multiset.mem_singleton] at m ⊢
  rcases m with (rfl|rfl)|rfl <;> simp

open CubicIrreducibleFamily in
/-- Irreducibility forbids reciprocal coefficients. This gives a
one-trace rejection whenever powering yields the inverse Frobenius orbit. -/
theorem irreducible_asymmetric {p : ℕ} [Fact p.Prime] {r : Row p} (hr : r∈family p) : r.1≠r.2 := by
  intro eq
  have ir : Irreducible (poly r):=(Finset.mem_filter.mp hr).2
  have root : (poly r).IsRoot 1:=by simp [poly,Polynomial.IsRoot,eq]
  have d:=Polynomial.degree_eq_one_of_irreducible_of_root ir root
  have nat:=Polynomial.natDegree_eq_of_degree_eq_some d
  rw [degree] at nat
  contradiction

open CubicIrreducibleFamily in
theorem inverse_orbit_rejects {p : ℕ} [Fact p.Prime] {r : Row p} (hr : r∈family p)
    {u : Ext p} (hu : u∈CubicIrreducibleFamily.roots r) {q : ℕ}
    (inverse : u^q=u⁻¹ ∨ u^q=(u^p)⁻¹ ∨ u^q=((u^p)^p)⁻¹) :
    u^q+(u^p)^q+((u^p)^p)^q≠u+u^p+(u^p)^p := by
  let v:=u^p
  let w:=v^p
  obtain ⟨_,back,_,_,_⟩:=orbit hr hu
  obtain ⟨A,B,norm⟩:=parameters hr hu
  have one : u*v*w=1:=by
    change u*u^p*(u^p)^p=1
    rwa [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at norm
  have rotate (x : Ext p) : (x^p)^q=(x^q)^p:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have equal : u^q+v^q+w^q=u⁻¹+v⁻¹+w⁻¹ := by
    change u^q+(u^p)^q+((u^p)^p)^q=_
    rw [rotate (u^p),rotate u]
    rcases inverse with a|a|a <;> rw [a] <;> simp only [inv_pow,back,v,w] <;> ring
  intro same
  apply irreducible_asymmetric hr
  apply (algebraMap (ZMod p) (Ext p)).injective
  change u^q+v^q+w^q=u+v+w at same
  rw [A,B,←pairs one]
  exact same.symm.trans equal

local instance : Fact (Nat.Prime 5):=⟨by decide⟩

/-- Two distinct 3-bit primes. Both cubics with reciprocal coefficients
3 and 4 are irreducible, but the partner seventh power changes 3 to 4
while fixing the forward coefficient 1. -/
theorem irreducible_control :
    ∀a : ZMod 5, eval 1 3 a≠0 ∧ eval 1 4 a≠0 := by decide +kernel

theorem control_readings :
    CubicPartnerReadings.moment 1 3 35 ≡ 1 [ZMOD 5] ∧
    CubicPartnerReadings.moment 3 1 35 ≡ 4 [ZMOD 5] := by decide +kernel

end PrimeFactors.CubicSingleTrace
