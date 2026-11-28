import PrimeFactors.FixedRatioFamilySieve
import PrimeFactors.FiniteRatioComponents

/-! Bound prime-ratio coverage using the measure of the union and the number of intervals. -/
namespace PrimeFactors.FixedRatioMergedSieve
open Finset MeasureTheory MixedPrefixSample FiniteRatioComponents FixedRatioFamilySieve
open scoped Classical
attribute [local irreducible] eligible primes bandHits X
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

private theorem mem_event {S : Finset Interval} {t : ℕ×ℕ} :
    t∈bandHits S Prod.fst Prod.snd ↔ t∈eligible ∧ (t.2:ℝ)/t.1∈region S := by
  simp only [bandHits,mem_filter,region,Set.mem_iUnion,interval,exists_prop]

private theorem normalize (x m e t : ℕ) (H : ℝ) (nh : 0≤H)
    (marg : x*m<41056*e) (count : (t:ℝ)≤m*H) : (x:ℝ)*t≤41056*e*H := by
  have mm : (x:ℝ)*m≤41056*e := by exact_mod_cast marg.le
  calc (x:ℝ)*t≤x*(m*H) := mul_le_mul_of_nonneg_left count (Nat.cast_nonneg _)
       _ = (x*m)*H := (mul_assoc ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right mm nh

/-- Any set of closed ratio intervals with ordered endpoints. Arbitrary
overlaps and singletons are allowed. X=2^1023 and the denominator is the
whole finite set of sorted 1024-bit prime pairs with 2048-bit product. -/
theorem merged (S : Finset Interval) (ord : ∀ i∈S, i.1 ≤ i.2) :
    (X:ℝ)*(bandHits S Prod.fst Prod.snd).card ≤ 41056*eligible.card*
      ((2*(X:ℝ)*volume.real (region S)+S.card)/11+S.card*2^323) := by
  obtain ⟨T,card,reg,tor,dis⟩ := merge S ord
  have mass := (total_length tor dis).symm
  rw [reg] at mass
  have cap := family T Prod.fst Prod.snd tor
  have eq : bandHits T Prod.fst Prod.snd=bandHits S Prod.fst Prod.snd := by
    ext t
    rw [mem_event,mem_event,reg]
  rw [eq,mass] at cap
  have cardR : (T.card:ℝ)≤S.card := Nat.cast_le.mpr card
  have pos : 0≤volume.real (region S) := ENNReal.toReal_nonneg
  apply normalize X primes.card eligible.card (bandHits S Prod.fst Prod.snd).card _ (by positivity) SquareRootPhasePopulation.marginal
  exact cap.trans (mul_le_mul_of_nonneg_left (by linarith only [cardR]) (Nat.cast_nonneg _))

end PrimeFactors.FixedRatioMergedSieve
