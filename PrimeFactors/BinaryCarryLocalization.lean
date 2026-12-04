import Mathlib.Combinatorics.Colex
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic

/-! # What carries can hide in a product of sparse binary integers

Every term of a sum of powers of two ends up at an occupied binary
position. Its displacement is bounded by the total drop in term count.
-/
namespace PrimeFactors.BinaryCarryLocalization

open Finset

noncomputable def bits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

noncomputable def value (s : Multiset ℕ) : ℕ := (s.map (fun i => 2^i)).sum

private theorem carry (a : ℕ) (s : Multiset ℕ) :
    value (a ::ₘ a ::ₘ s) = value ((a+1) ::ₘ s) := by
  simp [value,pow_succ]
  omega

/-- Each original position can move up at most once per lost term. -/
theorem locate (s : Multiset ℕ) :
    (bits (value s)).card ≤ s.card ∧
    ∀ a ∈ s, ∃ b ∈ bits (value s), a ≤ b ∧ b+(bits (value s)).card ≤ a+s.card := by
  classical
  by_cases distinct : s.Nodup
  · let t : Finset ℕ := ⟨s,distinct⟩
    have eq : bits (value s) = t := by
      change (∑ i ∈ t, 2^i).bitIndices.toFinset = t
      exact toFinset_bitIndices_twoPowSum _
    rw [eq]
    exact ⟨le_rfl,fun a ha => ⟨a,ha,le_rfl,le_rfl⟩⟩
  · rw [Multiset.nodup_iff_ne_cons_cons] at distinct
    push_neg at distinct
    obtain ⟨e,rest,rfl⟩ := distinct
    have ⟨count,cover⟩ := locate ((e+1) ::ₘ rest)
    rw [carry]
    simp only [Multiset.card_cons] at count cover ⊢
    refine ⟨by omega,?_⟩
    intro a ha
    by_cases same : a=e
    · obtain ⟨b,hb,lo,hi⟩ := cover (e+1) (Multiset.mem_cons_self ..)
      exact ⟨b,hb,by omega,by omega⟩
    · have kept : a∈rest := by simpa [same] using ha
      obtain ⟨b,hb,lo,hi⟩ := cover a (Multiset.mem_cons_of_mem kept)
      exact ⟨b,hb,lo,by omega⟩
termination_by s.card
decreasing_by subst s; simp

end PrimeFactors.BinaryCarryLocalization
