import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

namespace PrimeFactors.SignCollisions
open Finset

/-- Count ordered pairs, allowing the two entries to agree. -/
theorem collisions {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) :
    P.card ^ 2 ≤ Fintype.card β * (((P ×ˢ P).filter (fun z => f z.1 = f z.2)).card) := by
  let C := (P ×ˢ P).filter (fun z => f z.1 = f z.2)
  let F (b : β) := P.filter (fun x => f x = b)
  have byLabel (b : β) : C.filter (fun z => f z.1 = b) = F b ×ˢ F b := by
    refine Finset.ext fun z => ?_
    simp only [C,F,mem_filter,mem_product]
    exact ⟨fun ⟨⟨⟨x,y⟩,e⟩,u⟩ => ⟨⟨x,u⟩,⟨y,e.symm.trans u⟩⟩,
      fun ⟨⟨x,u⟩,⟨y,v⟩⟩ => ⟨⟨⟨x,y⟩,u.trans v.symm⟩,u⟩⟩
  have n : P.card = ∑ b, (F b).card :=
    card_eq_sum_card_fiberwise (f:=f) (t:=univ) (fun _ _ => mem_univ _)
  have pairs := card_eq_sum_card_fiberwise (s:=C) (t:=univ) (f:=fun z => f z.1)
    (fun _ _ => mem_univ _)
  simp_rw [byLabel, card_product, ←sq] at pairs
  change P.card^2 ≤ Fintype.card β * C.card
  rw [n,pairs]
  simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) univ 1 (fun b => (F b).card)

/-- Each diagonal pair contributes once. All remaining collisions are
ordered pairs with distinct indices. -/
theorem split_diagonal {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) :
    ((P ×ˢ P).filter (fun z => f z.1 = f z.2)).card =
      P.card + (P.offDiag.filter (fun z => f z.1 = f z.2)).card := by
  have diag : P.diag.filter (fun z => f z.1 = f z.2) = P.diag :=
    filter_true_of_mem (fun z hz => congrArg f (mem_diag.mp hz).2)
  rw [← diag_union_offDiag,filter_union,diag,card_union_of_disjoint,diag_card]
  exact (disjoint_diag_offDiag P).mono_right (filter_subset _ _)

/-- The exact minimum at these sizes is attained by evenly populated buckets. -/
theorem off_diagonal_492 {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (size : 2^492 ≤ P.card) (labels : Fintype.card β ≤ 2^256) :
    2^728 - 2^492 ≤ (P.offDiag.filter (fun z => f z.1 = f z.2)).card := by
  have h := collisions P f
  rw [split_diagonal, sq] at h
  have bound := ((Nat.mul_le_mul_right P.card size).trans h).trans (Nat.mul_le_mul_right _ labels)
  omega

theorem distinct_pairs {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (size : 2^492 ≤ P.card) (labels : Fintype.card β ≤ 2^256) :
    2^727 ≤ (P.offDiag.filter (fun z => f z.1 = f z.2)).card :=
  le_trans (by omega) (off_diagonal_492 P f size labels)

end PrimeFactors.SignCollisions
