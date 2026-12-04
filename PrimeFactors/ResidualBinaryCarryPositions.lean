import PrimeFactors.SparseProductPositions

/-! # Binary carries after removing known partial products

Known bits of both factors determine a rectangle of terms in their binary
product. Its value and cardinality can be subtracted before bounding how
far the remaining terms travel under binary carries. -/

namespace PrimeFactors.ResidualBinaryCarryPositions

open Finset BinaryCarryLocalization SparseProductPositions

noncomputable def sumOfPowers (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2^i

private theorem pairSum (s t : Finset ℕ) :
    ∑ ij ∈ s ×ˢ t, (2:ℕ)^(ij.1+ij.2) = sumOfPowers s * sumOfPowers t := by
  rw [sum_product]
  simp only [pow_add,←mul_sum,←sum_mul,sumOfPowers]

/-- Equal exponents from distinct remaining pairs retain their multiplicities. -/
noncomputable def residualTerms (p q : ℕ) (U V : Finset ℕ) : Multiset ℕ :=
  (((bits p ×ˢ bits q) \ (U ×ˢ V)).val).map (fun ij => ij.1+ij.2)

theorem residual_card {p q : ℕ} {U V : Finset ℕ} (left : U ⊆ bits p) (right : V ⊆ bits q) :
    (residualTerms p q U V).card = (bits p).card*(bits q).card - U.card*V.card := by
  simpa only [residualTerms,Multiset.card_map,Finset.card_product] using
    card_sdiff (product_subset_product left right)

theorem residual_value {p q : ℕ} {U V : Finset ℕ} (left : U ⊆ bits p) (right : V ⊆ bits q) :
    value (residualTerms p q U V) = p*q - sumOfPowers U * sumOfPowers V := by
  unfold value residualTerms
  rw [Multiset.map_map]
  change ∑ ij ∈ (bits p ×ˢ bits q) \ (U ×ˢ V), (2:ℕ)^(ij.1+ij.2) = _
  have partition := sum_sdiff (f:=fun ij : ℕ × ℕ => (2:ℕ)^(ij.1+ij.2))
    (product_subset_product left right)
  rw [pairSum, pairSum, show sumOfPowers (bits p)=p by simp [sumOfPowers,bits],
    show sumOfPowers (bits q)=q by simp [sumOfPowers,bits]] at partition
  rw [←partition,Nat.add_sub_cancel]

/-- Every surviving pair localizes in the residual, at the reduced term budget. -/
theorem localize {p q T : ℕ} {U V : Finset ℕ} (left : U ⊆ bits p) (right : V ⊆ bits q)
    (budget : (bits p).card*(bits q).card ≤ T) :
    let R := p*q - sumOfPowers U * sumOfPowers V
    let M := T - U.card*V.card
    (bits R).card ≤ M ∧ ∀ ij ∈ (bits p ×ˢ bits q) \ (U ×ˢ V), ij.1+ij.2 ∈ positions R M := by
  dsimp only
  obtain ⟨size,cover⟩ := locate (residualTerms p q U V)
  rw [residual_card left right,residual_value left right] at size cover
  refine ⟨by omega,?_⟩
  intro ij hij
  have kept : ij.1+ij.2 ∈ residualTerms p q U V := Multiset.mem_map.mpr ⟨ij,hij,rfl⟩
  obtain ⟨b,hb,lo,hi⟩ := cover _ kept
  exact mem_positions.mpr ⟨b,hb,lo,by omega⟩

/-- For either factor, an unknown bit still pairs with both endpoints of its partner. -/
theorem endpoints {p q T h : ℕ} (positive : 0<h)
    (left : {0,h} ⊆ bits p) (right : {0,h} ⊆ bits q)
    (budget : (bits p).card*(bits q).card ≤ T) :
    let R := p*q - (1+2^h)^2
    (bits R).card ≤ T-4 ∧ ∀ i ∈ (bits p ∪ bits q) \ {0,h},
      i ∈ positions R (T-4) ∧ i+h ∈ positions R (T-4) := by
  dsimp only
  have ne : 0≠h := by omega
  have mass : sumOfPowers {0,h} = 1+2^h := by simp [sumOfPowers,ne]
  have size : ({0,h}:Finset ℕ).card=2 := by simp [ne]
  obtain ⟨count,cover⟩ := localize left right budget
  rw [mass,size,show 2*2=4 by decide,←pow_two] at count cover
  refine ⟨count,?_⟩
  intro i hi
  obtain ⟨either,unknown⟩ := mem_sdiff.mp hi
  have shift (j : ℕ) (hj : j ∈ ({0,h}:Finset ℕ)) :
      i+j ∈ positions (p*q-(1+2^h)^2) (T-4) := by
    rcases mem_union.mp either with hp | hq
    · exact cover (i,j) (mem_sdiff.mpr ⟨mem_product.mpr ⟨hp,right hj⟩,
        fun both => unknown (mem_product.mp both).1⟩)
    · simpa only [Nat.add_comm] using cover (j,i) (mem_sdiff.mpr ⟨mem_product.mpr ⟨left hj,hq⟩,
        fun both => unknown (mem_product.mp both).2⟩)
  exact ⟨by simpa using shift 0 (by simp),shift h (by simp)⟩

end PrimeFactors.ResidualBinaryCarryPositions
