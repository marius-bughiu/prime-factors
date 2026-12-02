import PrimeFactors.SignedRowCoordinates
import PrimeFactors.SignedRowRunCounts

/-! A supplied initial word can retain at most an independent set in the
consecutive-coordinate graph for a fixed nonzero product residue. -/
namespace PrimeFactors.SignedRowSurvivors

open Finset SignedRowCoordinates OddPrefixShiftKernel
open scoped Classical

variable {d : ℕ} [Fact d.Prime]

noncomputable def vertices (n : ZMod d) := univ.filter (Vertex n)
noncomputable def edges (n : ZMod d) := (vertices n).filter fun t => t+1∈vertices n

noncomputable def survivors (n : ZMod d) (word : ℕ→Bit) := (vertices n).filter fun t =>
  ∃ a b : (ZMod d)ˣ, a.val*b.val=n ∧ coordinate n a.val b.val=t ∧
    ∀ j : ℕ, 0<j → j≤(d+2)/3 → column a (j:ZMod d)+column b j=word j

/-- Two consecutive represented classes cannot produce the same initial word. -/
theorem no_neighbors (odd : Odd d) {n : ZMod d} (np : n≠0) (word : ℕ→Bit) {t : ZMod d}
    (first : t∈survivors n word) : t+1∉survivors n word := by
  intro second
  obtain ⟨_,a,b,ab,xt,h₁⟩ := mem_filter.mp first
  obtain ⟨_,c,e,ce,yt,h₂⟩ := mem_filter.mp second
  have two : (2:ZMod d)≠0 := ((ZMod.isUnit_iff_coprime 2 d).mpr odd.coprime_two_left).ne_zero
  have rel := (relation_iff two np ab ce).mpr (Or.inr (Or.inr (by rw [xt,yt])))
  have neq : ¬Equivalent a.val b.val c.val e.val := by
    rw [←same_iff two np ab ce,xt,yt]; intro eq; exact (add_ne_left.2 one_ne_zero) eq.symm
  obtain ⟨_,j,jp,cut,disagree⟩ := OddGridSignedRelationThird.separation odd a b c e
    (ab.trans ce.symm) neq rel
  exact disagree ((h₁ j jp cut).trans (h₂ j jp cut).symm)

/-- The measured word must discard a vertex at one endpoint of each edge.
A discarded vertex covers at most its incoming edge and its outgoing edge. -/
theorem edge_budget (odd : Odd d) {n : ZMod d} (np : n≠0) (word : ℕ→Bit) :
    (edges n).card+2*(survivors n word).card≤2*(vertices n).card := by
  let missing := vertices n \ survivors n word
  have subset : survivors n word⊆vertices n := filter_subset ..
  have cover : edges n⊆missing∪missing.image (·-1) := by
    intro t ht
    obtain ⟨tv,next⟩ := mem_filter.mp ht
    by_cases keep : t∈survivors n word
    · apply mem_union_right; apply mem_image.mpr
      exact ⟨t+1,mem_sdiff.mpr ⟨next,no_neighbors odd np word keep⟩,add_sub_cancel_right ..⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨tv,keep⟩)
  have bound := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le (s:=missing) (f:=fun t=>t-1)) _))
  have count : missing.card+(survivors n word).card=(vertices n).card := card_sdiff_add_card_eq_card subset
  omega

private theorem same_sign {n : ZMod d} (np : n≠0) : ∃ s : Bool,
    ∀ x : ZMod d, IsSquare (n*x) ↔ SignedRowRunCounts.allowed s x := by
  rcases quadraticChar_dichotomy np with plus|minus
  · refine ⟨true,fun x => ?_⟩
    by_cases zero : x=0
    · simp [zero,SignedRowRunCounts.allowed]
    · rw [←quadraticChar_one_iff_isSquare (mul_ne_zero np zero),map_mul,plus,one_mul]
      simp [SignedRowRunCounts.allowed,zero]
  · refine ⟨false,fun x => ?_⟩
    by_cases zero : x=0
    · simp [zero,SignedRowRunCounts.allowed]
    · rw [←quadraticChar_one_iff_isSquare (mul_ne_zero np zero),map_mul,minus,neg_one_mul]
      simp only [SignedRowRunCounts.allowed,zero,false_or,Bool.false_eq_true,if_false]
      omega

/-- The factor-pair coordinates give the same graph as runs of quadratic
residues for the character sign of their public product. -/
theorem residue_graph {n : ZMod d} (np : n≠0) : ∃ s : Bool,
    vertices n=SignedRowRunCounts.vertices d s ∧ edges n=SignedRowRunCounts.edges d s := by
  obtain ⟨s,sign⟩ := same_sign np
  have v : vertices n=SignedRowRunCounts.vertices d s := by
    ext t; simp only [vertices,SignedRowRunCounts.vertices,mem_filter,mem_univ,true_and,Vertex,sign,and_comm]
  refine ⟨s,v,?_⟩
  ext t; simp only [edges,v,SignedRowRunCounts.vertices,SignedRowRunCounts.edges,mem_filter,mem_univ,true_and,
    add_sub_cancel_right,and_assoc,and_self_left]

/-- At every width congruent to three modulo four, each observed word retains
at most about three quarters of the classes using only the signed relations. -/
theorem survivors_bound (three : d%4=3) {n : ZMod d} (np : n≠0) (word : ℕ→Bit) :
    (16:ℤ)*(survivors n word).card≤3*(d:ℤ)+5-2*quadraticChar (ZMod d) 2 := by
  obtain ⟨s,v,e⟩ := residue_graph np
  have odd : Odd d := Nat.odd_iff.mpr (by omega)
  have cap := edge_budget odd np word
  rw [v,e] at cap
  have vcs := SignedRowRunCounts.vertex_count three s
  have ecs := SignedRowRunCounts.edge_count three s
  omega

end PrimeFactors.SignedRowSurvivors
