import PrimeFactors.ResidualBinaryCarryPositions

/-! Known factor bits restrict how many distinct bits the companion can
still carry. Counting those positions gives a public rejection criterion. -/
namespace PrimeFactors.ResidualPartnerCapacity

open Finset BinaryCarryLocalization SparseProductPositions ResidualBinaryCarryPositions

/-- The prior contains possible positions for the companion's unknown bits. -/
noncomputable def allowed (N T : ℕ) (U V prior : Finset ℕ) : Finset ℕ :=
  prior.filter fun j => ∀ i∈U,
    i+j ∈ positions (N-sumOfPowers U*sumOfPowers V) (T-U.card*V.card)

theorem cover {p q T : ℕ} {U V prior : Finset ℕ}
    (left : U⊆bits p) (right : V⊆bits q) (earlier : bits q \ V ⊆ prior)
    (budget : (bits p).card*(bits q).card≤T) :
    bits q \ V ⊆ allowed (p*q) T U V prior := by
  intro j hj
  apply mem_filter.mpr
  refine ⟨earlier hj,fun i hi => ?_⟩
  have item : (i,j)∈(bits p ×ˢ bits q) \ (U ×ˢ V) :=
    mem_sdiff.mpr ⟨mem_product.mpr ⟨left hi,(mem_sdiff.mp hj).1⟩,
      fun pair => (mem_sdiff.mp hj).2 (mem_product.mp pair).2⟩
  exact (localize left right budget).2 _ item

theorem partner_weight {p q T : ℕ} {U V prior : Finset ℕ}
    (left : U⊆bits p) (right : V⊆bits q) (earlier : bits q \ V ⊆ prior)
    (budget : (bits p).card*(bits q).card≤T) :
    (bits q).card ≤ V.card + (allowed (p*q) T U V prior).card := by
  have size := card_le_card (cover left right earlier budget)
  rw [card_sdiff right] at size
  omega

/-- At least enough partial products must remain to account for every one
in the residual. Distinct possible positions cap the companion's weight. -/
theorem necessary {p q T : ℕ} {U V prior : Finset ℕ}
    (left : U⊆bits p) (right : V⊆bits q) (earlier : bits q \ V ⊆ prior)
    (budget : (bits p).card*(bits q).card≤T) :
    (bits (p*q-sumOfPowers U*sumOfPowers V)).card + U.card*V.card ≤
      (bits p).card*(V.card + (allowed (p*q) T U V prior).card) := by
  have observed := (localize left right (Nat.le_refl ((bits p).card*(bits q).card))).1
  have sub := Nat.mul_le_mul (card_le_card left) (card_le_card right)
  have terms : (bits (p*q-sumOfPowers U*sumOfPowers V)).card + U.card*V.card ≤
      (bits p).card*(bits q).card := by omega
  exact terms.trans (Nat.mul_le_mul_left _ (partner_weight left right earlier budget))

end PrimeFactors.ResidualPartnerCapacity
