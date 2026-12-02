import PrimeFactors.EarlyOddGridPopulation
import Mathlib.Algebra.Order.Chebyshev

/-! # A collision floor for consecutive normalized prefix readings

The existing folded Farey-cell bound controls the number of occupied words.
Cauchy–Schwarz converts it to a lower bound for two independent, uniformly
sampled endings from the same public product class. -/

namespace PrimeFactors.LehmerConsecutiveCollisions

open Finset EarlyOddGridPopulation
open scoped Classical

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- Number of ordered pairs of rows with the same word, including the diagonal. -/
noncomputable def matching (f : α → β) :=
  ((univ : Finset (α × α)).filter fun z => f z.1 = f z.2).card

/-- The probability of a collision is at least the reciprocal of the
number of occupied words, even when their frequencies are unequal. -/
theorem occupied_floor (f : α → β) :
    (Fintype.card α)^2 ≤ (univ.image f).card * matching f := by
  let words := univ.image f
  let fiber := fun b => univ.filter (fun x => f x = b)
  let pairs := (univ : Finset (α × α)).filter fun z => f z.1 = f z.2
  have maps : Set.MapsTo f (univ : Finset α) words :=
    fun x _ => mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have pairMaps : Set.MapsTo (fun z : α × α => f z.1) pairs words :=
    fun z _ => maps (mem_univ z.1)
  have byWord (b : β) : pairs.filter (fun z => f z.1 = b) = fiber b ×ˢ fiber b := by
    ext z; simp only [pairs,fiber,mem_filter,mem_univ,true_and,mem_product]; aesop
  have n := card_eq_sum_card_fiberwise maps
  have count := card_eq_sum_card_fiberwise pairMaps
  simp_rw [byWord,card_product,←sq] at count
  rw [card_univ] at n
  calc
    _ = (∑ b ∈ words,(fiber b).card)^2 := congrArg (·^2) n
    _ ≤ words.card * (∑ b ∈ words,(fiber b).card^2) := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [←count]; rfl

/-- A fixed odd prime grid has a polynomial lower bound on full prefix
collision probability, uniformly over the public product class. -/
theorem farey_floor {d J : ℕ} [Fact d.Prime] (odd : Odd d) (short : J < d)
    (r : U d) :
    (d-1)^2 ≤ 4*((cells J+1).choose 2)*matching (word J r) := by
  have limit := (occupied_floor (word J r)).trans
    (Nat.mul_le_mul_right _ (word_bound odd short r))
  simpa only [U,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : d.Prime)] using limit

end PrimeFactors.LehmerConsecutiveCollisions
