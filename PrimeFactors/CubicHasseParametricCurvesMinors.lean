import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! The integer coefficient minors certify exactly when the numerator and
denominator of a public rational function are dependent in the residue field. -/
noncomputable section
namespace PrimeFactors.CubicHasseParametricCurvesMinors
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type*} [Field K]

theorem dependent_iff (f g : K[X]) :
    (∀ i j : ℕ, f.coeff i*g.coeff j=f.coeff j*g.coeff i) ↔
      g=0 ∨ ∃ c : K, f=C c*g := by
  constructor
  · intro h
    by_cases zero : g=0
    · exact Or.inl zero
    · right
      have nz : g.coeff g.natDegree≠0:=leadingCoeff_ne_zero.mpr zero
      refine ⟨f.coeff g.natDegree/g.coeff g.natDegree,?_⟩
      ext i
      rw [coeff_C_mul]
      rw [div_mul_eq_mul_div,eq_div_iff nz]
      exact h i g.natDegree
  · rintro (rfl|⟨c,rfl⟩) i j
    · simp
    · simp only [coeff_C_mul];ring

noncomputable def minor (F G : ℤ[X]) (i j : ℕ) := F.coeff i*G.coeff j-F.coeff j*G.coeff i
noncomputable def indices (F G : ℤ[X]) := F.support∪G.support

/-- Only indices occurring in the public coefficient lists are needed. -/
noncomputable def minorContent (F G : ℤ[X]) : ℕ :=
  (indices F G).gcd fun i=>(indices F G).gcd fun j=>(minor F G i j).natAbs

noncomputable def red (p : ℕ) (F : ℤ[X]) := F.map (Int.castRingHom (ZMod p))

theorem divides_iff (p : ℕ) [Fact p.Prime] (F G : ℤ[X]) :
    p∣minorContent F G ↔ red p G=0 ∨ ∃ c : ZMod p, red p F=C c*red p G := by
  rw [←dependent_iff]
  have support (i : ℕ) (hu : i∉indices F G) : F.coeff i=0 ∧ G.coeff i=0:=by
    simp only [indices,mem_union,not_or] at hu
    exact ⟨not_mem_support_iff.mp hu.1,not_mem_support_iff.mp hu.2⟩
  have bridge (i j : ℕ) : p∣(minor F G i j).natAbs ↔
      (red p F).coeff i*(red p G).coeff j=(red p F).coeff j*(red p G).coeff i := by
    rw [←Int.natCast_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [minor,red,coeff_map,sub_eq_zero]
  dsimp only [minorContent]
  constructor
  · intro h i j
    apply (bridge i j).mp
    by_cases ii : i∈indices F G
    · by_cases jj : j∈indices F G
      · exact dvd_gcd_iff.mp (dvd_gcd_iff.mp h i ii) j jj
      · obtain ⟨f,g⟩:=support j jj;simp [minor,f,g]
    · obtain ⟨f,g⟩:=support i ii;simp [minor,f,g]
  · intro h
    exact dvd_gcd_iff.mpr (fun i _=>dvd_gcd_iff.mpr (fun j _=>(bridge i j).mpr (h i j)))

/-- For each prime divisor of the public modulus, a single gcd records
polynomial collapse, including identically zero denominators. -/
theorem screen {p N : ℕ} [Fact p.Prime] (dp : p∣N) (F G : ℤ[X]) :
    p∣N.gcd (minorContent F G) ↔ red p G=0 ∨ ∃ c : ZMod p, red p F=C c*red p G := by
  rw [Nat.dvd_gcd_iff,and_iff_right dp,divides_iff]

end PrimeFactors.CubicHasseParametricCurvesMinors
