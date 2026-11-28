import PrimeFactors.WeightedEndpointOtherAllocations

/-!
# A stronger bound for large preselected positive offsets

Fixing the larger prime makes the deviation linear in the smaller prime.
Far from the endpoint its slope is large enough to count those smaller
partners much more tightly than with the product window alone.
-/
namespace PrimeFactors.WeightedEndpointFarOffsets

open Finset MixedPrefixSample FixedRatioPublicEdge WeightedEndpointSparseOffsets
open private PrimeFactors.WeightedEndpointSparseOffsets.data
    PrimeFactors.WeightedEndpointSparseOffsets.offset_sub from PrimeFactors.WeightedEndpointSparseOffsets
open private PrimeFactors.card_le_real_diameter from PrimeFactors.WeightedBands
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible primes WeightedEndpointSparseOffsets.slice

private theorem error_identity {q : ℕ} (p : ℕ) (qm : q∈primes) :
    deviation 3 2 U ((p:ℝ)*q) q*U=((U:ℝ)-q)*(3*p-2*U) := by
  rw [primes,mem_filter] at qm
  have qp : (q:ℝ)≠0 := by exact_mod_cast qm.2.ne_zero
  have up : (U:ℝ)≠0 := by norm_num [U]
  unfold deviation
  field_simp
  ring

/-- A deviation of at least t requires at least t units of deficit at q. -/
theorem deficit {p q : ℕ} {t : ℝ} (m : (p,q)∈slice t) : t≤(U:ℝ)-q := by
  obtain ⟨pm,qm,_,qu,_,_,d⟩ := PrimeFactors.WeightedEndpointSparseOffsets.data m
  rw [primes,mem_filter,mem_Ico] at pm
  have pu : (p:ℝ)≤U := by exact_mod_cast (show p≤U from pm.1.2.le)
  have slope : 3*(p:ℝ)-2*U≤U := by linarith only [pu]
  apply (mul_le_mul_iff_of_pos_right (by norm_num [U] : 0<(U:ℝ))).mp
  exact (mul_le_mul_of_nonneg_right d.1 (Nat.cast_nonneg U)).trans
    ((error_identity p qm).le.trans (mul_le_mul_of_nonneg_left slope (sub_nonneg.mpr qu.le)))

/-- Within a common unit-width class at fixed q, the span in p times
3(U−q) is at most U. -/
theorem partner_width {p q r : ℕ} {t : ℝ} (m : (p,q)∈slice t) (n : (r,q)∈slice t) :
    ((r:ℝ)-p)*(3*((U:ℝ)-q))≤U := by
  obtain ⟨_,qm,_,_,_,_,d⟩ := PrimeFactors.WeightedEndpointSparseOffsets.data m
  obtain ⟨_,_,_,_,_,_,e⟩ := PrimeFactors.WeightedEndpointSparseOffsets.data n
  have close : deviation 3 2 U ((r:ℝ)*q) q-deviation 3 2 U ((p:ℝ)*q) q ≤ 1 := by
    linarith only [d.1,e.2]
  have mult := mul_le_mul_of_nonneg_right close (Nat.cast_nonneg (α:=ℝ) U)
  rw [sub_mul,error_identity r qm,error_identity p qm,one_mul] at mult
  nlinarith only [mult]

/-- An individual large positive deviation class has few possible partners per larger prime. -/
theorem far_cap {t : ℝ} (far : 2^900≤t) : (slice t).card ≤ (13*2^497+1)*(2^123+1) := by
  let Q := (slice t).image Prod.snd
  let P (q : ℕ) := primes.filter fun p => (p,q)∈slice t
  have qdiam : (Q.card:ℝ)≤13*2^497+1 := by
    apply PrimeFactors.card_le_real_diameter Q (by positivity)
    intro q qm s sm ord
    obtain ⟨⟨p,q⟩,m,rfl⟩ := mem_image.mp qm
    obtain ⟨⟨r,s⟩,n,rfl⟩ := mem_image.mp sm
    have rat := (div_le_one (by norm_num [U] : 0<(U:ℝ))).mpr (PrimeFactors.WeightedEndpointSparseOffsets.data m).2.2.2.1.le
    have bound := mul_le_mul_of_nonneg_left rat (by norm_num : 0≤13*(2:ℝ)^497)
    have castH : ((13*2^497:ℕ):ℝ)=13*(2:ℝ)^497 := by norm_num
    apply (diameter m n ord).trans
    change ((13*2^497:ℕ):ℝ)*((q:ℝ)/U)≤13*2^497
    rw [castH]
    simpa only [mul_one] using bound
  have qc : Q.card≤13*2^497+1 := by exact_mod_cast qdiam
  have pc (q : ℕ) : (P q).card≤2^123+1 := by
    have bound := PrimeFactors.card_le_real_diameter (P q) (D:=(2:ℝ)^123) (by positivity) (by
      intro p pm r rm ord
      have m := (mem_filter.mp pm).2
      have n := (mem_filter.mp rm).2
      have gap := far.trans (deficit m)
      have delta : 0≤(r:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast ord)
      have mult := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gap (by norm_num : (0:ℝ)≤3)) delta
      have width := mult.trans (partner_width m n)
      apply (mul_le_mul_iff_of_pos_right (by norm_num : (0:ℝ)<3*2^900)).mp
      exact width.trans (by norm_num [U]))
    exact_mod_cast bound
  let row (q : ℕ) := (P q).image fun p => (p,q)
  have sub : slice t⊆Q.biUnion row := by
    rintro ⟨p,q⟩ m
    exact mem_biUnion.mpr ⟨q,mem_image_of_mem Prod.snd m,mem_image_of_mem _
      (mem_filter.mpr ⟨(PrimeFactors.WeightedEndpointSparseOffsets.data m).1,m⟩ : p∈P q)⟩
  calc (slice t).card ≤ ∑ q∈Q,(row q).card := (card_le_card sub).trans card_biUnion_le
       _ ≤ ∑ _q∈Q,(2^123+1) := sum_le_sum (fun q _ => card_image_le.trans (pc q))
       _ = Q.card*(2^123+1) := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ qc

/-- Even 2^800 preselected offsets in this tail yield a proper factor
on fewer than one in 2^76 admitted products under the finite estimates.
The count includes all four ways to distribute the multiplier six. -/
theorem far_menu {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1))
    (tail : ∀ j∈J, (2:ℝ)^900≤r+j) (budget : J.card≤2^800)
    (est : FixedRatioEdgeDenominator.FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^76*(WeightedEndpointOtherAllocations.properHits choose J).card < FixedRatioEdgeDenominator.inputs.card := by
  let cap : ℕ := (13*2^497+1)*(2^123+1)
  have genuine : (offsetHits choose J).card ≤ J.card*cap := calc
    _ ≤ ∑ j∈J,(slice (r+(j:ℝ))).card :=
      (card_le_card (PrimeFactors.WeightedEndpointSparseOffsets.offset_sub J rounds)).trans card_biUnion_le
    _ ≤ ∑ _j∈J,cap := sum_le_sum (fun j h => far_cap (tail j h))
    _ = _ := by simp
  have proper : (WeightedEndpointOtherAllocations.properHits choose J).card ≤ J.card*2^624 := calc
    _ ≤ _ := (card_le_card (WeightedEndpointOtherAllocations.proper_subset choose J)).trans (card_union_le _ _)
    _ ≤ _ := Nat.add_le_add genuine (WeightedEndpointOtherAllocations.other_cap J rounds)
    _ ≤ _ := by
      rw [←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by decide +kernel : cap+9*(2^500+1)≤2^624)
  have bound := Nat.mul_le_mul_left (2^76) (proper.trans (Nat.mul_le_mul_right _ budget))
  exact (bound.trans (by decide +kernel : 2^76*(2^800*2^624)≤2^1500)).trans_lt
    (FixedRatioEdgeDenominator.population_of_finite est table)

end PrimeFactors.WeightedEndpointFarOffsets
