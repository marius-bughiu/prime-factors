import PrimeFactors.WeightedEndpointAllProducts
import PrimeFactors.NearEndpointPrimes
import PrimeFactors.FixedRatioDyadicExample
import PrimeFactors.QuotientStripEarlyPrimeIntervals

/-!
# A fixed larger prime for which nearest rounding gives the genuine 3:2 sum

Fix a certified prime q just below 2^1024. Every smaller prime in a short
interval about 2U/3 has endpoint error strictly below one half. A previously
published smaller prime supplies an unconditional example. Counting the
whole interval uses the explicit prime-counting premise Counts.
-/

namespace PrimeFactors.WeightedEndpointAllProducts
open Finset MixedPrefixSample
open FixedRatioPublicEdge (U)
open InteriorBatchPopulation (firstPrimes Counts)
open private PrimeFactors.FixedRatioBandExamples.eligible_pair from PrimeFactors.FixedRatioBandExamples
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible primes firstPrimes

/-- The previously certified prime 2^1024 − 26,096,496,244,809,999. -/
abbrev fixedQ := U-NearEndpointPrimes.smallerOffset
private abbrev mid := 2*U/3
private abbrev width := 7*2^964
abbrev partnerLow : ℕ := mid-width
abbrev partnerHigh : ℕ := mid+width

/-- A fixed previously certified larger prime gives a strip of smaller
partners whose weighted endpoint error is strictly below half a unit. -/
theorem known_prime_strip_strict {p : ℕ} (pm : p∈firstPrimes partnerLow partnerHigh) :
    (p,fixedQ)∈eligible ∧ |((3*p+2*fixedQ:ℕ):ℝ)-endpoint 3 2 (p*fixedQ)|<1/2 := by
  rw [firstPrimes,mem_filter,mem_Icc] at pm
  obtain ⟨⟨pl,ph⟩,pr⟩ := pm
  have el : (p,fixedQ)∈eligible := PrimeFactors.FixedRatioBandExamples.eligible_pair
    pr NearEndpointPrimes.smallerOffset_prime
      ⟨(by decide +kernel : X≤partnerLow).trans pl,
        ph.trans_lt (by decide +kernel : partnerHigh<fixedQ),by decide +kernel,
        (by decide +kernel : 2*X^2≤partnerLow*fixedQ).trans (Nat.mul_le_mul_right _ pl)⟩
  refine ⟨el,abs_lt.mpr ?_⟩
  simp only [endpoint,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  have plr : (partnerLow:ℝ)≤p := by exact_mod_cast pl
  have phr : (p:ℝ)≤partnerHigh := by exact_mod_cast ph
  let D : ℝ := NearEndpointPrimes.smallerOffset
  have dn : 0≤D := Nat.cast_nonneg _
  have qr : (fixedQ:ℝ)=(U:ℝ)-D := Nat.cast_sub (by decide +kernel)
  have low : -(U:ℝ)/2 < D*(3*(p:ℝ)-2*U) := calc
    _ < D*(3*(partnerLow:ℝ)-2*U) := by norm_num [D,U,partnerLow,mid,width,NearEndpointPrimes.smallerOffset]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [plr]) dn
  have high : D*(3*(p:ℝ)-2*U)<(U:ℝ)/2 := calc
    _ ≤ D*(3*(partnerHigh:ℝ)-2*U) := mul_le_mul_of_nonneg_left (by linarith only [phr]) dn
    _ < _ := by norm_num [D,U,partnerHigh,mid,width,NearEndpointPrimes.smallerOffset]
  have area : 3*(p:ℝ)+2*fixedQ-(2*U+3*(p*fixedQ)/U) = D*(3*p-2*U)/U := by
    rw [qr]
    field_simp
    ring
  change -(1/2:ℝ) < 3*(p:ℝ)+2*fixedQ-(2*U+3*(p*fixedQ)/U) ∧
    3*(p:ℝ)+2*fixedQ-(2*U+3*(p*fixedQ)/U) < 1/2
  rw [area]
  have up : 0<(U:ℝ) := by norm_num [U]
  constructor
  · apply (lt_div_iff₀ up).mpr
    convert low using 1; ring
  · apply (div_lt_iff₀ up).mpr
    convert high using 1; ring

theorem known_prime_strip {p : ℕ} (pm : p∈firstPrimes partnerLow partnerHigh) :
    (p,fixedQ)∈near 6 4 := by
  obtain ⟨el,strict⟩ := known_prime_strip_strict pm
  apply (nearest_iff (a:=3) (b:=2)).mpr
  exact ⟨el,by simpa only [endpoint,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using strict.le⟩

/-- Reusing the smaller factor from a previously certified product gives a
concrete eligible input in this family without a prime-counting assumption. -/
theorem nonempty : (FixedRatioDyadicExample.p,fixedQ)∈near 6 4 := by
  apply known_prime_strip
  rw [firstPrimes,mem_filter,mem_Icc]
  exact ⟨by decide +kernel,FixedRatioDyadicExample.p_prime⟩

private theorem count_strip {S : Finset (ℕ×ℕ)} (C : Counts)
    (inside : ∀ p∈firstPrimes partnerLow partnerHigh, (p,fixedQ)∈S) :
    2^958<S.card := by
  let P := firstPrimes partnerLow partnerHigh
  have count := C.lower partnerLow partnerHigh (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have required : 710*(2^958+57*2^512)<partnerHigh-partnerLow := by decide +kernel
  have size : 2^958<P.card := by
    dsimp only [P]
    omega
  have sub : P.image (fun p => (p,fixedQ))⊆S := by
    intro z hz
    obtain ⟨p,pm,rfl⟩ := mem_image.mp hz
    exact inside p pm
  have inject : Set.InjOn (fun p : ℕ => (p,fixedQ)) (P : Set ℕ) :=
    fun _ _ _ _ eq => congrArg Prod.fst eq
  exact size.trans_le ((card_image_of_injOn inject).ge.trans (card_le_card sub))

/-- The sole population premise is the repository's finite Schoenfeld
interval bound. Each different smaller partner gives a distinct pair. -/
theorem lower_count (C : Counts) : 2^958<(near 6 4).card :=
  count_strip C (fun _ pm => known_prime_strip pm)

/-- Conditional lower frequency inside the same finite sample as the
unconditional upper cap, for the nearest integer with either tie convention. -/
theorem lower_fraction (C : Counts) : eligible.card<2^1070*(near 6 4).card := by
  have e := QuotientStripEarlyPrimeIntervals.eligible_upper C
  have id : (2:ℕ)^2028=2^1070*2^958 := by decide +kernel
  rw [id] at e
  exact e.trans_lt (Nat.mul_lt_mul_of_pos_left (lower_count C) (by positivity))

/-- Any rule that returns a nearest integer agrees with the true sum on
the selected family, since its endpoint error is strictly below one half. -/
theorem chosen_nearest {p : ℕ} (pm : p∈firstPrimes partnerLow partnerHigh) (choose : ℕ→ℤ)
    (close : ∀ N, |(choose N:ℝ)-endpoint 3 2 N|≤1/2) :
    (p,fixedQ)∈matched 3 2 choose := by
  obtain ⟨el,strict⟩ := known_prime_strip_strict pm
  refine mem_filter.mpr ⟨el,?_⟩
  let t : ℤ := (3*p+2*fixedQ:ℕ)
  let c : ℤ := choose (p*fixedQ)
  have margin : |(t:ℝ)-endpoint 3 2 (p*fixedQ)|<1/2 := by
    simpa only [t,Int.cast_natCast] using strict
  have rounded : |(c:ℝ)-endpoint 3 2 (p*fixedQ)|≤1/2 := close _
  have one : c<t+1 := by
    exact_mod_cast (show (c:ℝ)<t+1 by linarith only [(abs_lt.mp margin).1,(abs_le.mp rounded).2])
  have two : t<c+1 := by
    exact_mod_cast (show (t:ℝ)<c+1 by linarith only [(abs_lt.mp margin).2,(abs_le.mp rounded).1])
  change c=t
  omega

/-- The fixed nearest-integer rule may break ties in either direction.
The upper bound is unconditional; the lower bound uses Counts. -/
theorem choice_frequency (choose : ℕ→ℤ) (close : ∀ N, |(choose N:ℝ)-endpoint 3 2 N|≤1/2) :
    2^992*(matched 3 2 choose).card<eligible.card ∧
      (Counts → eligible.card<2^1070*(matched 3 2 choose).card) := by
  constructor
  · exact (Nat.mul_le_mul_left _ (card_le_card (matched_nearest_subset close))).trans_lt
      (nearest_three (by decide : 3≤3) 2)
  · intro C
    have pos := count_strip C (fun _ pm => chosen_nearest pm choose close)
    exact (QuotientStripEarlyPrimeIntervals.eligible_upper C).trans_lt
      ((by decide +kernel : (2:ℕ)^2028=2^1070*2^958) ▸
        Nat.mul_lt_mul_of_pos_left pos (by positivity : 0<(2:ℕ)^1070))

end PrimeFactors.WeightedEndpointAllProducts
