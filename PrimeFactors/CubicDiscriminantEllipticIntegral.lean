import PrimeFactors.CubicDiscriminantElliptic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree

/-! Integral j-invariants on the smooth rational trace family. -/
namespace PrimeFactors.CubicDiscriminantEllipticIntegral

open Polynomial CubicDiscriminantElliptic

private theorem integer_cases (r : ℤ) (dv : r^3-27 ∣ 243*r) : r=0 ∨ r= -6 := by
  by_cases z : r=0
  · exact Or.inl z
  have cap : |r^3-27|≤|243*r|:=by
    simpa only [Int.abs_eq_natAbs,Int.ofNat_le] using
      Int.natAbs_le_of_dvd_ne_zero dv (mul_ne_zero (by decide) z)
  have grows (x:ℤ) (large:17≤x) : 243*x+27<x^3:=by
    have nonneg : 0≤x^2-289:=by nlinarith only [sq_nonneg (x-17),large]
    nlinarith only [mul_nonneg (show 0≤x by omega) nonneg,large]
  have hi : r≤16:=by
    by_contra! h
    have g:=grows r h
    rw [abs_of_pos (by linarith : 0<r^3-27),abs_of_pos (by omega : 0<243*r)] at cap
    omega
  have lo : -16≤r:=by
    by_contra! h
    have g:=grows (-r) (by omega)
    rw [show (-r)^3= -(r^3) by ring] at g
    rw [abs_of_neg (by linarith : r^3-27<0),abs_of_neg (by omega : 243*r<0)] at cap
    omega
  interval_cases r <;> norm_num at dv ⊢

/-- A rational j-invariant in this family can be an algebraic integer only
when the rational trace itself equals zero or minus six. -/
theorem classify (r : ℚ) [(model r).IsElliptic] :
    IsIntegral ℤ (model r).j ↔ r=0 ∨ r= -6 := by
  rw [invariant (by norm_num) r]
  constructor
  · intro jInt
    letI : IsIntegrallyClosed ℤ:=GCDMonoid.toIsIntegrallyClosed
    have rootInt:=IsIntegral.of_pow (by decide : 0<3) jInt
    obtain ⟨h,hh⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral rootInt
    change (h:ℚ)=r*(r^3+216)/(r^3-27) at hh
    have nz:=sub_ne_zero.mpr ((good (by norm_num) r).mp inferInstance)
    have eq:=(eq_div_iff nz).mp hh
    let smaller : ℤ[X]:=C h*X^3-C 216*X-C (27*h)
    have small : smaller.degree≤(3:WithBot ℕ):=by unfold smaller;compute_degree
    have ri : IsIntegral ℤ r:=by
      refine ⟨X^4-smaller,monic_X_pow_sub (small.trans_lt (by decide)),?_⟩
      simp only [smaller,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,eq_intCast (algebraMap ℤ ℚ),
        Int.cast_mul,Int.cast_ofNat];linear_combination -eq
    obtain ⟨a,ha⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral ri
    change (a:ℚ)=r at ha
    subst r
    have cross : h*(a^3-27)=a*(a^3+216):=by exact_mod_cast eq
    have dv : a^3-27∣243*a:=⟨h-a,by linear_combination -cross⟩
    rcases integer_cases a dv with z|z <;> rw [z] <;> norm_num
  · rintro (z|z) <;> rw [z] <;> norm_num <;> exact isIntegral_zero

end PrimeFactors.CubicDiscriminantEllipticIntegral
