import PrimeFactors.QuotientStripFixedRationalPrimeBand
import PrimeFactors.SquareRootPhasePopulation
import PrimeFactors.QuotientStripEarlyPrimeIntervals

/-!
# How rarely the fixed 3:2 ratio band can hit actual prime pairs

For each first prime, bound the number of possible integer partners by the
length of its interval. The normalization uses the unconditional prime
marginal bound of SquareRootPhasePopulation.
-/

namespace PrimeFactors.QuotientStripFixedRationalLimit
open Finset MixedPrefixSample QuotientStripFixedRationalPrimeBand
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] primes eligible

/-- Count possible second factors by their integer spacing in a ratio band. -/
theorem partner_bound {p : ℕ} {c r : ℝ} {H : ℕ} (pp : 0<p) (budget : 2*r*p+1≤H)
    (S : Finset ℕ) (inside : ∀ q∈S, (q:ℝ)/p∈Set.Icc (c-r) (c+r)) : S.card≤H := by
  rcases S.eq_empty_or_nonempty with empty|members
  · simp [empty]
  let l := S.min' members
  let h := S.max' members
  have lp := (inside l (min'_mem _ _)).1
  have hp := (inside h (max'_mem _ _)).2
  have pos : 0<(p:ℝ) := by exact_mod_cast pp
  have span : (h:ℝ)+1≤l+H := by
    linarith only [(le_div_iff₀ pos).mp lp,(div_le_iff₀ pos).mp hp,budget]
  have count : h+1≤l+H := by exact_mod_cast span
  have cover : S⊆Icc l h := fun i im => mem_Icc.mpr ⟨min'_le _ _ im,le_max' _ _ im⟩
  exact (card_le_card cover).trans (by rw [Nat.card_Icc]; omega)

/-- At full width, the larger fixed 3:2 band can hit fewer than one in
2^483 sorted prime pairs, without any short-prime-interval hypothesis. -/
theorem rare : 2^483*(hits 15).card<eligible.card := by
  let Q (p : ℕ) := primes.filter fun q : ℕ =>
    (q:ℝ)/p∈Set.Icc (3/2-radius 15) (3/2+radius 15)
  have each (p : ℕ) (pm : p∈primes) : (Q p).card≤2^524 := by
    rw [primes,mem_filter,mem_Ico] at pm
    have cap : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pm.1.2.le.trans (by decide +kernel : 2*X≤2^1024)
    apply partner_bound (c:=3/2) (r:=radius 15) pm.2.pos _ _ (fun q qm => (mem_filter.mp qm).2)
    change 2*(15/2^505)*(p:ℝ)+1≤((2^524:ℕ):ℝ)
    push_cast
    linarith only [cap]
  have cover : hits 15⊆primes.biUnion fun p => (Q p).image fun q => (p,q) := by
    rintro ⟨p,q⟩ hm
    obtain ⟨hpq,inc⟩ := mem_hits.mp hm
    rw [eligible,sample,mem_filter] at hpq
    obtain ⟨pm,qm,_⟩ := MixedPrefixSample.mem_ordered.mp hpq.1
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_filter.mpr ⟨qm,inc⟩ : q∈Q p)⟩
  have n := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _
    (fun p pm => card_image_le.trans (each p pm)))
  have scale : (2:ℕ)^483*2^524*41056≤X := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  calc
    _ ≤ 41056*(2^483*(primes.card*2^524)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ n)
    _ = (2^483*2^524*41056)*primes.card := by ac_rfl
    _ ≤ X*primes.card := Nat.mul_le_mul_right _ scale
    _ < 41056*eligible.card := SquareRootPhasePopulation.marginal

/-- A two-sided proportion for the same fixed band and the same finite prime
population. Only the lower proportion needs the short-interval estimates. -/
theorem frequency (C : InteriorBatchPopulation.Counts) (D : DGMAtCenters) :
    eligible.card<2^508*(hits 15).card ∧ 2^483*(hits 15).card<eligible.card := by
  refine ⟨(QuotientStripEarlyPrimeIntervals.eligible_upper C).trans_lt ?_,rare⟩
  rw [show (2:ℕ)^2028=2^508*2^1520 by decide +kernel]
  exact Nat.mul_lt_mul_of_pos_left (population C D).1 (by positivity)

/-- A small worked analogue of the fixed 3:2 interval, with radius 1/128. -/
theorem small_example :
    QuotientStripAdaptiveTrace.enclosure (Real.sqrt 25807) (191/128) (193/128) 3 2={787} := by
  let K := Real.sqrt 25807
  have kp : 0<K := Real.sqrt_pos.mpr (by norm_num)
  have ks : K<161 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have arc := QuotientStripRationalTrace.arc_radius (a:=3) (b:=2) (K:=K)
    (lo:=191/128) (hi:=193/128) (r:=1/128) kp (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have span := QuotientStripAdaptiveTrace.rounded_of_pairwise (by positivity) arc
  let u := QuotientStripTraceWidth.upperTrace K (191/128) (193/128) 3 2
  let l := QuotientStripTraceWidth.lowerTrace K (191/128) (193/128) 3 2
  have small : u-l<1 := by
    exact_mod_cast (show (u:ℝ)-l<1 by change (u:ℝ)-l≤_ at span; push_cast at span; linarith only [span,ks])
  have card : (Finset.Icc l u).card≤1 := by rw [Int.card_Icc]; omega
  have hit := QuotientStripAdaptiveTrace.factor_mem (K:=K) (lo:=191/128) (hi:=193/128)
    (p:=131) (q:=197) 3 2 kp (by norm_num) (by norm_num) (by decide)
    (by dsimp [K]; rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by norm_num)
  change (787:ℤ)∈Finset.Icc l u at hit
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hit,fun z hz => Finset.card_le_one.mp card z hz _ hit⟩

end PrimeFactors.QuotientStripFixedRationalLimit
