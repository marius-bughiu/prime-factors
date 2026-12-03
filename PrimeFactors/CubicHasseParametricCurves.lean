import PrimeFactors.CubicHasseRandomCurvesPopulation

/-! Finite fibers of a nonconstant rational j-map and their effect on
the actual own-prime Hasse coefficients of a one-parameter family. -/
noncomputable section
namespace PrimeFactors.CubicHasseParametricCurves
open Polynomial Finset CubicHasseRandomCurves CubicHasseRandomCurvesPopulation
open scoped Classical Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- The j-coordinate is normalized by 1728. The admitted set may also
exclude poles of a curve model or parameters with bad reduction. -/
structure Family (p : ℕ) [Fact p.Prime] where
  domain : Finset (ZMod p)
  model : ZMod p → Row (ZMod p)
  num : (ZMod p)[X]
  den : (ZMod p)[X]
  smooth : ∀ t∈domain, delta (model t)≠0
  regular : ∀ t∈domain, den.eval t≠0
  presents : ∀ t∈domain, label (model t)*den.eval t=num.eval t

noncomputable def openSet (g : (ZMod p)[X]) := univ.filter fun t=>g.eval t≠0

/-- The standard presentation from short Weierstrass coefficient polynomials. -/
noncomputable def polynomialFamily (A B : (ZMod p)[X]) : Family p where
  domain := openSet (4*A^3+27*B^2)
  model t := (A.eval t,B.eval t)
  num := 4*A^3
  den := 4*A^3+27*B^2
  smooth t ht := by simpa [openSet,delta] using ht
  regular t ht := (mem_filter.mp ht).2
  presents t ht := by
    have ne := (mem_filter.mp ht).2
    simp only [eval_add,eval_mul,eval_pow,eval_ofNat] at ne ⊢
    exact div_mul_cancel₀ _ ne

noncomputable def nonconstant (f g : (ZMod p)[X]) := ∀ j : ZMod p, f≠C j*g

noncomputable def hits (A : Family p) := A.domain.filter fun t=>own ((p-1)/2) (A.model t)=0

theorem hits_sub (A : Family p) : hits A⊆A.domain := filter_subset ..

theorem parameter_bound (large : 3<p) (A : Family p) (nc : nonconstant A.num A.den) :
    (hits A).card≤(ss p).card*max A.num.natDegree A.den.natDegree := by
  let D:=max A.num.natDegree A.den.natDegree
  let key (t : ZMod p) :=label (A.model t)
  have incl (t : ZMod p) (ht : t∈hits A) : key t∈ss p :=
    (local_zero large (A.smooth t (hits_sub A ht))).mpr (mem_filter.mp ht).2
  rw [card_eq_sum_card_fiberwise (f:=key) (t:=ss p) incl]
  calc
    _≤∑ j∈ss p,D:=by
      apply sum_le_sum
      intro j _
      let P:=A.num-C j*A.den
      have nz : P≠0:=sub_ne_zero.mpr (nc j)
      have sub : ((hits A).filter fun t=>key t=j) ⊆ P.roots.toFinset:=by
        intro t ht
        obtain ⟨hit,same⟩:=mem_filter.mp ht
        have eq:=A.presents t (hits_sub A hit)
        change label (A.model t)=j at same
        rw [same] at eq
        exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simp [P,←eq]))
      have deg : P.natDegree≤D:=natDegree_sub_le_of_le le_rfl (natDegree_C_mul_le ..)
      exact (card_le_card sub).trans (P.roots.toFinset_card_le.trans (P.card_roots'.trans deg))
    _=_:=by simp [D]

theorem domain_bound {g : (ZMod p)[X]} (ng : g≠0) : p≤(openSet g).card+g.natDegree := by
  have sub : (univ.filter fun t=>g.eval t=0)⊆g.roots.toFinset:=by
    intro t ht; exact Multiset.mem_toFinset.mpr ((mem_roots ng).mpr (mem_filter.mp ht).2)
  have count:= (card_le_card sub).trans (g.roots.toFinset_card_le.trans g.card_roots')
  have total:=filter_card_add_filter_neg_card_eq_card (s:=univ) (p:=fun t=>g.eval t=0)
  rw [card_univ,ZMod.card] at total
  change (univ.filter fun t=>g.eval t=0).card+(openSet g).card=p at total
  omega

/-- Over a nonempty admitted set, an identically constant j-map gives a
uniform Hasse status, including all its smooth twists. -/
theorem constant (large : 3<p) (A : Family p) {j : ZMod p} (eq : A.num=C j*A.den) :
    hits A=if j∈ss p then A.domain else ∅ := by
  ext t
  by_cases ht : t∈A.domain
  · have jval:=A.presents t ht
    rw [eq,eval_mul,eval_C] at jval
    have lab:=mul_right_cancel₀ (A.regular t ht) jval
    have status:=local_zero large (A.smooth t ht)
    rw [lab] at status
    split_ifs <;> simp_all [hits]
  · split_ifs <;> simp [hits,ht]

end PrimeFactors.CubicHasseParametricCurves
