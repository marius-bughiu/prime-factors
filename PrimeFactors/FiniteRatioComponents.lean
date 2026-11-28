import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Finset.Card

/-! Represent a finite union of closed real intervals by disjoint components, preserving singleton points. -/
namespace PrimeFactors.FiniteRatioComponents
open Finset MeasureTheory
open scoped Classical
abbrev Interval := ℝ×ℝ
def interval (i : Interval) := Set.Icc i.1 i.2
def region (S : Finset Interval) : Set ℝ := ⋃ i∈S, interval i
private theorem mem_region {S : Finset Interval} {x : ℝ} : x∈region S ↔ ∃ i∈S, x∈interval i := by
  simp only [region,Set.mem_iUnion,exists_prop]

/-- Merging two overlapping closed intervals strictly decreases their count.
The final components have total length equal to the Lebesgue length of the union. -/
theorem merge (S : Finset Interval) (ord : ∀ i∈S, i.1 ≤ i.2) :
    ∃ T : Finset Interval, T.card≤S.card ∧ region T=region S ∧ (∀ i∈T, i.1 ≤ i.2) ∧
      ((T:Set Interval)).PairwiseDisjoint interval := by
  classical
  generalize eqn : S.card=n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases clash : ∃ i∈S, ∃ j∈S, i≠j ∧ ∃ x, x∈interval i ∧ x∈interval j
    · obtain ⟨i,im,j,jm,ne,x,xi,xj⟩ := clash
      let m : Interval := (min i.1 j.1,max i.2 j.2)
      let T := insert m ((S.erase i).erase j)
      have union : interval i∪interval j=interval m :=
        Set.Icc_union_Icc' (xj.1.trans xi.2) (xi.1.trans xj.2)
      have same : region T=region S := by
        ext v
        rw [mem_region,mem_region]
        constructor
        · rintro ⟨r,rm,vr⟩
          rcases mem_insert.mp rm with rfl|old
          · rw [←union] at vr
            exact vr.elim (fun vi => ⟨i,im,vi⟩) (fun vj => ⟨j,jm,vj⟩)
          · exact ⟨r,(mem_erase.mp (mem_erase.mp old).2).2,vr⟩
        · rintro ⟨r,rm,vr⟩
          by_cases ri : r=i
          · exact ⟨m,mem_insert_self ..,union ▸ (Or.inl (ri ▸ vr) : v∈interval i∪interval j)⟩
          by_cases rj : r=j
          · exact ⟨m,mem_insert_self ..,union ▸ (Or.inr (rj ▸ vr) : v∈interval i∪interval j)⟩
          exact ⟨r,mem_insert_of_mem (mem_erase.mpr ⟨rj,mem_erase.mpr ⟨ri,rm⟩⟩),vr⟩
      have cap := card_insert_le m ((S.erase i).erase j)
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,jm⟩),card_erase_of_mem im] at cap
      have one : 0<(S.erase i).card := card_pos.mpr ⟨j,mem_erase.mpr ⟨ne.symm,jm⟩⟩
      rw [card_erase_of_mem im] at one
      have less : T.card<n := by dsimp only [T]; omega
      have tord (r : Interval) (inc : r∈T) : r.1 ≤ r.2 := by
        rcases mem_insert.mp inc with rfl|old
        · exact ((min_le_left _ _).trans (ord i im)).trans (le_max_left _ _)
        · exact ord r (mem_erase.mp (mem_erase.mp old).2).2
      obtain ⟨C,card,reg,vld,pw⟩ := ih T.card less T tord rfl
      exact ⟨C,card.trans less.le,reg.trans same,vld,pw⟩
    · refine ⟨S,eqn.le,rfl,ord,?_⟩
      intro i im j jm ne
      intro points hi hj x hx
      exact False.elim (clash ⟨i,im,j,jm,ne,x,hi hx,hj hx⟩)

theorem total_length {S : Finset Interval} (ord : ∀ i∈S, i.1 ≤ i.2)
    (dis : ((S:Set Interval)).PairwiseDisjoint interval) :
    volume.real (region S)=∑i∈S,(i.2 - i.1) := by
  unfold region
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_Icc) (fun _ _ => by simp [interval,Real.volume_Icc])]
  exact sum_congr rfl (fun i im => Real.volume_real_Icc_of_le (ord i im))
end PrimeFactors.FiniteRatioComponents
