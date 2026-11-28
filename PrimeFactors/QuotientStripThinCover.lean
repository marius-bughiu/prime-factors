import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic

/-!
# A subcover of closed intervals of multiplicity at most two

In a minimum-cardinality subcover, among the intervals containing a point
one can keep an interval extending furthest left and one extending furthest
right. Every other interval containing the point would be redundant.
-/

namespace PrimeFactors.QuotientStripThinCover

/-- The target set can be arbitrary. The bound on multiplicity holds everywhere
in the linear order, including the endpoints of the intervals. -/
theorem thin_on {ι α : Type*} [LinearOrder α] (bins : Finset ι) (lo hi : ι→α) (X : Set α)
    (covers : ∀ x∈X, ∃ i∈bins, x∈Set.Icc (lo i) (hi i)) :
    ∃ S⊆bins, (∀ x∈X, ∃ i∈S, x∈Set.Icc (lo i) (hi i)) ∧
      ∀ x : α, (S.filter fun i => lo i≤x ∧ x≤hi i).card≤2 := by
  classical
  let Covers (S : Finset ι) := ∀ x∈X, ∃ i∈S, x∈Set.Icc (lo i) (hi i)
  let pool := bins.powerset.filter Covers
  have whole : bins∈pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),covers⟩
  obtain ⟨S,hm,least⟩ := pool.exists_min_image Finset.card ⟨bins,whole⟩
  obtain ⟨sub,cover⟩ := Finset.mem_filter.mp hm
  have included := Finset.mem_powerset.mp sub
  refine ⟨S,included,cover,?_⟩
  intro x
  let active := S.filter fun i => lo i≤x ∧ x≤hi i
  change active.card≤2
  by_cases has : active.Nonempty
  · obtain ⟨l,lm,left⟩ := active.exists_min_image lo has
    obtain ⟨r,rm,right⟩ := active.exists_max_image hi has
    obtain ⟨ls,_,lx⟩ := Finset.mem_filter.mp lm
    obtain ⟨rs,rx,_⟩ := Finset.mem_filter.mp rm
    suffices active⊆{l,r} from (Finset.card_le_card this).trans Finset.card_le_two
    intro i im
    by_contra outside
    have il : l≠i := fun eq => outside (by simp [←eq])
    have ir : r≠i := fun eq => outside (by simp [←eq])
    have smaller : Covers (S.erase i) := by
      intro y hy
      obtain ⟨j,jm,jy⟩ := cover y hy
      by_cases same : j=i
      · subst j
        rcases le_total y x with yl|yr
        · exact ⟨l,Finset.mem_erase.mpr ⟨il,ls⟩,(left i im).trans jy.1,yl.trans lx⟩
        · exact ⟨r,Finset.mem_erase.mpr ⟨ir,rs⟩,rx.trans yr,jy.2.trans (right i im)⟩
      · exact ⟨j,Finset.mem_erase.mpr ⟨same,jm⟩,jy⟩
    have member : S.erase i∈pool := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans included),smaller⟩
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp im).1)) (least _ member)
  · simp [Finset.not_nonempty_iff_eq_empty.mp has]

/-- A finite closed cover of the public ratio range has a subcover in which
even a shared endpoint belongs to at most two intervals. -/
theorem thin {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    ∃ S⊆bins, (∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈S, ρ∈Set.Icc (lo i) (hi i)) ∧
      ∀ ρ : ℝ, (S.filter fun i => lo i≤ρ ∧ ρ≤hi i).card≤2 :=
  thin_on bins lo hi _ covers

end PrimeFactors.QuotientStripThinCover
