import PrimeFactors.SignedMaskPopulation

/-! # Masks selected using the upper signed word

The decoder already receives the upper integer. A mask may therefore be a
different function of the bit position at every upper integer. Only the
remaining mask choices at a given upper integer have to be charged. -/
namespace PrimeFactors.SignedAdaptiveMaskPopulation

open Finset MixedPrefixSample PrimeGridWindowPopulation SignedMaskEncoding
open SignedMaskPopulation (Proper capacity)
open private PrimeFactors.PrimeGridWindowPopulation.bounds from PrimeFactors.PrimeGridWindowPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

abbrev Upper := Fin (2^1024+1)
abbrev Policy := Upper → ℕ → Bool

/-- This is the upper integer encoded by the nonadjacent signed digits.
Its value is independent of the mask. -/
noncomputable def upper (n : ℕ) : Upper := (code (fun _=>false) n).1

theorem upper_eq (f : ℕ → Bool) (n : ℕ) : upper n=(code f n).1 := rfl

theorem upper_error {n : ℕ} (width : n<2^2048) :
    |(n:ℤ)-(2:ℤ)^1024*(upper n).val|<(2:ℤ)^1024 := near_center (fun _=>false) width

/-- The signed upper integer can equal the ordinary quotient or its successor. -/
theorem upper_floor {n : ℕ} (width : n<2^2048) :
    n/2^1024≤(upper n).val ∧ (upper n).val≤n/2^1024+1 := by
  obtain ⟨left,right⟩ := abs_lt.mp (upper_error width)
  omega

/-- Which side gets recorded can itself depend on the transmitted upper word. -/
noncomputable def smallMask (f : ℕ → Bool) : ℕ → Bool :=
  if (lowPositions f).card≤512 then f else fun i=> !f i

private theorem small (f : ℕ → Bool) : (lowPositions (smallMask f)).card≤512 := by
  unfold smallMask
  split
  · assumption
  · exact (small_side f).resolve_left (by assumption)

private theorem small_proper (f : ℕ → Bool) (n : ℕ) :
    Proper n (selected (smallMask f) n) ↔ Proper n (selected f n) := by
  unfold smallMask
  split
  · rfl
  · exact SignedMaskPopulation.proper_complement f n

abbrev Transcript (F : Policy) := (h : Upper) × (↥(lowPositions (F h)) → Fin 3)

private noncomputable def recordAt (F : Policy) (n : ℕ) : Transcript F :=
  ⟨upper n,(code (F (upper n)) n).2⟩

private noncomputable def readAt (F : Policy) (c : Transcript F) : ℤ :=
  decode (F c.1) (c.1,c.2)

private noncomputable def centerAt (F : Policy) (c : Transcript F) : ℤ :=
  center (F c.1) (c.1,c.2)

/-- Fixing the upper word determines both the mask and which lower trits
appear in the record. The sizes of these dependent fibers add. -/
theorem transcript_count (F : Policy) :
    Fintype.card (Transcript F)=∑ h : Upper, 3^(lowPositions (F h)).card := by
  simp [Transcript,Fintype.card_sigma,Fintype.card_fun]

noncomputable def hits (F : Policy) := products.filter (fun n=>Proper n (selected (F (upper n)) n))

attribute [local irreducible] products eligible hits

/-- A more detailed bound retains the individual cost at each upper word. -/
theorem variable_count (F : Policy) :
    (hits F).card≤8*(∑ h : Upper, 3^(lowPositions (smallMask (F h))).card) := by
  let G (h : Upper) := smallMask (F h)
  have size := SignedMaskPopulation.encoded (hits F) (recordAt G) (readAt G) (centerAt G) (by
    intro n hn
    rw [hits,mem_filter] at hn
    obtain ⟨prod,proper⟩ := hn
    have width := (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2
    have correct : readAt G (recordAt G n)=selected (G (upper n)) n :=
      (selected_eq_decode (G (upper n)) width).symm
    rw [correct]
    exact ⟨prod,(small_proper (F (upper n)) n).mpr proper,selected_bound _ width,
      near_center (G (upper n)) width⟩)
  simpa only [transcript_count] using size

/-- Any single policy determined by the canonical upper integer has the
same capacity as a fixed mask. Its values at different heads are unrelated. -/
theorem count (F : Policy) : (hits F).card≤capacity := by
  have localCount : (∑ h : Upper, 3^(lowPositions (smallMask (F h))).card)≤
      ∑ _h : Upper, (3:ℕ)^512 := Finset.sum_le_sum (fun h _=>
    Nat.pow_le_pow_right (by decide : 0<3) (small (F h)))
  have total : (∑ _h : Upper, (3:ℕ)^512)=(2^1024+1)*3^512 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  exact (variable_count F).trans (Nat.mul_le_mul_left 8 (localCount.trans_eq total))

theorem fraction (F : Policy) : 2^183*(hits F).card<eligible.card := by
  have numerical : 21000000*(2^183*capacity)≤2^2046 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count F))).trans_lt
    (numerical.trans_lt ChebyshevPrimeSample.eligible_count))

/-- The palette is indexed anew at every upper integer. The existential
choice covers every way of selecting the index using the entire input. -/
noncomputable def menuHits {M : ℕ} (F : Upper → Fin M → ℕ → Bool) :=
  products.filter (fun n=>∃ i : Fin M, Proper n (selected (F (upper n) i) n))

theorem menu_count {M : ℕ} (F : Upper → Fin M → ℕ → Bool) :
    (menuHits F).card≤M*capacity := by
  have eq : menuHits F=univ.biUnion (fun i : Fin M=>hits (fun h=>F h i)) := by
    ext n
    simp only [menuHits,hits,mem_filter,mem_biUnion,mem_univ,true_and]
    tauto
  rw [eq]
  simpa using card_biUnion_le_card_mul (univ : Finset (Fin M)) (fun i=>hits (fun h=>F h i))
    capacity (fun i _=>count (fun h=>F h i))

/-- All M choices count, even if the successful index is deliberately
picked after inspecting the lower word. -/
theorem menu_fraction {M : ℕ} (F : Upper → Fin M → ℕ → Bool) (pos : 0<M) :
    2^183*(menuHits F).card<M*eligible.card := by
  have bound : 2^183*capacity<eligible.card := by
    have numerical : 21000000*(2^183*capacity)≤2^2046 := by decide +kernel
    exact Nat.lt_of_mul_lt_mul_left (numerical.trans_lt ChebyshevPrimeSample.eligible_count)
  calc
    _ ≤ 2^183*(M*capacity) := Nat.mul_le_mul_left _ (menu_count F)
    _ = M*(2^183*capacity) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left bound pos

/-- At most b bits of extra mask choice cost at most b bits in the exponent. -/
theorem bits_fraction {b : ℕ} (budget : b≤183) (F : Upper → Fin (2^b) → ℕ → Bool) :
    2^(183-b)*(menuHits F).card<eligible.card := by
  have bound := menu_fraction F (by positivity)
  have eq : (2:ℕ)^183=2^b*2^(183-b) := by rw [←pow_add,Nat.add_sub_of_le budget]
  rw [eq,Nat.mul_assoc] at bound
  exact Nat.lt_of_mul_lt_mul_left bound

/-- The supplementary statistic may inspect all lower digits. The policy
uses only its b-bit output and the canonical upper integer to choose the mask. -/
theorem statistic_fraction {b : ℕ} (budget : b≤183) (F : Upper → Fin (2^b) → ℕ → Bool)
    (tag : ℕ → Fin (2^b)) :
    2^(183-b)*(products.filter (fun n=>Proper n (selected (F (upper n) (tag n)) n))).card <
      eligible.card := by
  have sub : products.filter (fun n=>Proper n (selected (F (upper n) (tag n)) n))⊆menuHits F := by
    intro n hn
    obtain ⟨prod,hit⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨prod,tag n,hit⟩
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt (bits_fraction budget F)

end PrimeFactors.SignedAdaptiveMaskPopulation
