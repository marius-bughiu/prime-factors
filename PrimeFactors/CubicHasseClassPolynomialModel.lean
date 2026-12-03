import PrimeFactors.CubicHasseClassPolynomialContent

/-! A public sufficient good-reduction check for the integral j-model in a
finite monogenic algebra. No class-number assumption enters this algebra. -/
noncomputable section
namespace PrimeFactors.CubicHasseClassPolynomialModel

open Polynomial CubicHasseClassPolynomial CubicHasseClassPolynomialContent
open scoped Polynomial Classical
variable {K : Type*} [Field K]

private def short (A B : K) : K[X] := X^3+C A*X+C B

private lemma short_smooth (A B : K) (unit : 4*A^3+27*B^2≠0) :
    (short A B).natDegree=3 ∧ (short A B).Separable := by
  constructor
  · unfold short;compute_degree <;> norm_num
  · let f:=short A B
    let V : K[X]:=3*(3*C B-2*C A*X)
    have der : f.derivative=3*X^2+C A := by simp [f,short,derivative_pow,derivative_mul,map_ofNat]
    have bez : (3*V)*f+(4*(C A)^2-X*V)*f.derivative=C (4*A^3+27*B^2) := by
      rw [der]
      simp only [f,V,short,map_add,map_mul,map_pow,map_ofNat]
      ring
    let I:K[X]:=C (4*A^3+27*B^2)⁻¹
    change f.Separable
    apply (separable_def' f).mpr
    refine ⟨I*(3*V),I*(4*(C A)^2-X*V),?_⟩
    calc
      _ = I*((3*V)*f+(4*(C A)^2-X*V)*f.derivative) := by ring
      _ = _ := by
        rw [bez]
        change C (4*A^3+27*B^2)⁻¹ * C (4*A^3+27*B^2)=1
        rw [←C_mul,inv_mul_cancel₀ unit,C_1]

/-- Generic short equation with the quotient generator as its j-invariant. -/
noncomputable def model (H : ℤ[X]) : (AdjoinRoot H)[X] :=
  let j:=AdjoinRoot.root H
  X^3+C (3*j*(1728-j))*X+C (2*j*(1728-j)^2)

private lemma at_root {H : ℤ[X]} {u:K} (hu : IsJ H u) :
    (model H).map (atRoot u hu)=short (3*u*(1728-u)) (2*u*(1728-u)^2) := by
  simp [model,short,atRoot,AdjoinRoot.lift_root,map_ofNat]

private lemma nonzero_js {p : ℕ} [Fact p.Prime] [CharP K p] {j : K}
    (big : 3<p) (a : j≠0) (b : j≠1728) :
    4*(3*j*(1728-j))^3+27*(2*j*(1728-j)^2)^2≠0 := by
  have two : (2:K)≠0 := by
    exact fun h=>(Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p))
      ((CharP.cast_eq_zero_iff K p 2).mp h)
  have three : (3:K)≠0 := by
    exact fun h=>(Nat.not_dvd_of_pos_of_lt (by decide) big) ((CharP.cast_eq_zero_iff K p 3).mp h)
  rw [show 4*(3*j*(1728-j))^3+27*(2*j*(1728-j)^2)^2=
    2^8*3^6*j^2*(1728-j)^3 by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three))
    (pow_ne_zero _ a)) (pow_ne_zero _ (sub_ne_zero.mpr b.symm))

/-- The generic model has smooth geometric reductions wherever the
two ordinary integer evaluations H(0),H(1728) are units. -/
theorem smooth {H : ℤ[X]} {p : ℕ} [Fact p.Prime] (big : 3<p)
    (good0 : ¬(p:ℤ)∣H.eval 0) (good1728 : ¬(p:ℤ)∣H.eval 1728) : Smooth (model H) p := by
  intro u hu
  let K:=Geometric p
  have away (n:ℤ) (good : ¬(p:ℤ)∣H.eval n) : u≠(n:K) := by
    intro same
    have h:=(show H.eval₂ (Int.castRingHom K) u=0 from hu)
    rw [same,eval₂_at_intCast] at h
    exact good ((CharP.intCast_eq_zero_iff K p _).mp h)
  rw [at_root hu]
  apply short_smooth
  apply nonzero_js big
  · simpa only [Int.cast_zero] using away 0 good0
  · simpa only [Int.cast_ofNat] using away 1728 good1728

/-- A single check at N discharges both local nonsingularity conditions. -/
theorem smooth_of_coprime {H : ℤ[X]} {p N : ℕ} [Fact p.Prime] (big:3<p) (divides:p∣N)
    (publicCheck : N.Coprime ((H.eval 0).natAbs * (H.eval 1728).natAbs)) : Smooth (model H) p := by
  have co:=publicCheck.of_dvd_left divides
  have prime:=(Fact.out : p.Prime)
  have no:=prime.coprime_iff_not_dvd.mp co
  apply smooth big
  · intro dv
    have d : p∣(H.eval 0).natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
    exact no (dvd_mul_of_dvd_left d _)
  · intro dv
    have d : p∣(H.eval 1728).natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
    exact no (dvd_mul_of_dvd_right d _)

end PrimeFactors.CubicHasseClassPolynomialModel
