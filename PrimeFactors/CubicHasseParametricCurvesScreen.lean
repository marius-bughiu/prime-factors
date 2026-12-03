import PrimeFactors.CubicHasseParametricCurves
import PrimeFactors.CubicHasseParametricCurvesMinors

/-! A constancy check on every admitted parameter agrees with the public
coefficient test as soon as the admitted set exceeds the presentation degree. -/
noncomputable section
namespace PrimeFactors.CubicHasseParametricCurvesScreen
open Polynomial Finset CubicHasseParametricCurves CubicHasseParametricCurvesMinors
open CubicHasseRandomCurves
open scoped Classical Polynomial
variable {p : ℕ} [Fact p.Prime]

noncomputable def denominatorContent (G : ℤ[X]) : ℕ := G.support.gcd fun i=>(G.coeff i).natAbs

theorem denominator_zero (G : ℤ[X]) :
    p∣denominatorContent G ↔ red p G=0 := by
  rw [denominatorContent,Finset.dvd_gcd_iff]
  constructor
  · intro h
    ext i
    by_cases hi : i∈G.support
    · simpa [red,coeff_map] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr (h i hi))
    · simp [red,coeff_map,not_mem_support_iff.mp hi]
  · intro h i _
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa [red,coeff_map] using congrArg (fun P : (ZMod p)[X]=>P.coeff i) h

theorem same_label (A : Family p) (j : ZMod p)
    (room : max A.num.natDegree A.den.natDegree<A.domain.card) :
    (∀ t∈A.domain, label (A.model t)=j) ↔ A.num=C j*A.den := by
  constructor
  · intro flat
    by_contra fail
    let P:=A.num-C j*A.den
    have ne : P≠0:=sub_ne_zero.mpr fail
    have cap : A.domain.card≤P.natDegree:=by
      apply P.card_le_degree_of_subset_roots
      intro t ht
      have e:=A.presents t ht
      rw [flat t ht] at e
      exact (mem_roots ne).mpr (by simp [P,←e])
    exact (Nat.not_le_of_lt room) (cap.trans (natDegree_sub_le_of_le le_rfl (natDegree_C_mul_le ..)))
  · intro pol t ht
    have e:=A.presents t ht
    rw [pol,eval_mul,eval_C] at e
    exact mul_right_cancel₀ (A.regular t ht) e

/-- Genus-zero rational j-parameter collapse is detected before evaluating
any curve. The nonzero-denominator assumption has its separate content test. -/
theorem screen_values {N : ℕ} (dp : p∣N) (A : Family p) (F G : ℤ[X])
    (eqf : A.num=red p F) (eqg : A.den=red p G) (ng : ¬p∣denominatorContent G)
    (room : max A.num.natDegree A.den.natDegree<A.domain.card) :
    p∣N.gcd (minorContent F G) ↔ ∃ j, ∀ t∈A.domain, label (A.model t)=j := by
  rw [screen dp,or_iff_right (mt (denominator_zero G).mpr ng),←eqf,←eqg]
  exact exists_congr fun j=>(same_label A j room).symm

end PrimeFactors.CubicHasseParametricCurvesScreen
