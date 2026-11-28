import PrimeFactors.FixedRatioBudgetFrequency

/-!
# How many eligible prime pairs lie directly inside the two narrow bands?

For a fixed smaller prime, the covered partners span at most 856·2^512
or 2,566·2^512 consecutive integers. The unconditional Brun–Titchmarsh
inequality bounds the number of primes in each span. The upper bound on
the pool of smaller primes uses the unconditional theta table separately.
-/
namespace PrimeFactors.FixedRatioCoveredDenominator
open Finset MixedPrefixSample
open QuotientStripFixedRationalPrimeBand (hits radius mem_hits)
open FixedRatioBudgetFrequency (pool pool_price)
open FixedRatioBandPopulationShare (RangeTable)
open InteriorBatchPopulation (U)
open private PrimeFactors.FixedRatioBandPopulationShare.factor_box from PrimeFactors.FixedRatioBandPopulationShare
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] hits eligible primes pool

private abbrev H : ℕ := 2^512
private abbrev width (w : ℕ) := (171*w+1)*H

private theorem first_prime {p q w : ℕ} (which : w=5 ∨ w=15) (hit : (p,q)∈hits w) :
    p∈pool ∧ q∈primes := by
  have small : radius w≤1/1024 := by rcases which with rfl|rfl <;> norm_num [radius]
  obtain ⟨pm,qm⟩ := PrimeFactors.FixedRatioBandPopulationShare.factor_box hit small
  rw [pool]
  exact ⟨pm,qm⟩

private theorem interval {p w : ℕ} (which : w=5 ∨ w=15) (S : Finset ℕ)
    (all : ∀ q∈S,(p,q)∈hits w) (nonempty : S.Nonempty) :
    ∃ n : ℕ, 0<n ∧ S⊆(Ioc n (n+width w)).filter Nat.Prime := by
  let l := S.min' nonempty
  let h := S.max' nonempty
  have lm : l∈S := min'_mem ..
  have hm : h∈S := max'_mem ..
  obtain ⟨pm,lp⟩ := first_prime which (all l lm)
  rw [pool] at pm
  obtain ⟨pr,_,_,top⟩ := FixedRatioBandUnconditionalIntervals.mem_segment.mp pm
  have pcap : (p:ℝ)≤684*2^1014 := by exact_mod_cast top
  have pos : (0:ℝ)<p := by exact_mod_cast pr.pos
  have lower := (le_div_iff₀ pos).mp (mem_hits.mp (all l lm)).2.1
  have upper := (div_le_iff₀ pos).mp (mem_hits.mp (all h hm)).2.2
  have maxWidth : h+1≤l+width w := by
    suffices (h:ℝ)+1≤l+(width w:ℕ) by exact_mod_cast this
    rcases which with rfl|rfl <;> norm_num [radius,width,H] at lower upper ⊢ <;>
      linarith only [lower,upper,pcap]
  rw [primes,mem_filter,mem_Ico] at lp
  have xl : 2≤l := (by decide +kernel : 2≤X).trans lp.1.1
  refine ⟨l-1,by omega,?_⟩
  intro q qm
  have prime := (first_prime which (all q qm)).2
  rw [primes,mem_filter] at prime
  have lq : l≤q := min'_le _ _ qm
  have qh : q≤h := le_max' _ _ qm
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,prime.2⟩

/-- Only Brun–Titchmarsh is needed for the number of partners of a fixed p.
The strict limits are 5·2^512 and 15·2^512 in the respective bands. -/
theorem partner_cap (bt : WeightedCrowdingEstimates.BrunTitchmarsh) {p w : ℕ}
    (which : w=5 ∨ w=15) (S : Finset ℕ) (all : ∀ q∈S,(p,q)∈hits w) :
    S.card<w*H := by
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · rw [empty,card_empty]
    rcases which with rfl|rfl <;> decide +kernel
  obtain ⟨n,np,sub⟩ := interval which S all nonempty
  have dy : 1<width w := by rcases which with rfl|rfl <;> decide +kernel
  have bound := bt n (width w) np dy
  have count := WeightedCrowdingEstimates.count_eq n (n+width w) (by omega)
  rw [←count,Nat.cast_add,add_sub_cancel_left] at bound
  have long : (2:ℝ)^512≤(width w:ℕ) := by rcases which with rfl|rfl <;> norm_num [width,H]
  have lg : (352:ℝ)≤Real.log (width w) := by
    apply le_trans _ (Real.log_le_log (by positivity) long)
    rw [Real.log_pow]; norm_num1; linarith only [Real.log_two_gt_d9]
  have cap := (lt_div_iff₀ ((by norm_num : (0:ℝ)<352).trans_le lg)).mp bound
  have card : (S.card:ℝ)≤((Ioc n (n+width w)).filter Nat.Prime).card := by exact_mod_cast card_le_card sub
  have rate := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (((Ioc n (n+width w)).filter Nat.Prime).card) : _≤_)
  have result : (S.card:ℝ) < (w*H:ℕ) := by
    rcases which with rfl|rfl <;> norm_num only [width,H,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat] at cap rate card ⊢ <;> linarith only [cap,rate,card]
  exact_mod_cast result

private theorem total (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {w : ℕ} (which : w=5 ∨ w=15) :
    7500*(hits w).card<w*(U*H) := by
  let row (p : ℕ) := primes.filter fun q => (p,q)∈hits w
  have cover : hits w⊆pool.biUnion fun p => (row p).image fun q => (p,q) := by
    rintro ⟨p,q⟩ hm
    obtain ⟨pm,qm⟩ := first_prime which hm
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_filter.mpr ⟨qm,hm⟩ : q∈row p)⟩
  have each (p : ℕ) : (row p).card≤w*H-1 := by
    have h := partner_cap bt which (row p) (fun q qm => (mem_filter.mp qm).2)
    omega
  have size := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _
    (fun p _ => card_image_le.trans (each p)))
  have wp : 0<w*H := by rcases which with rfl|rfl <;> decide +kernel
  calc
    _ ≤ 7500*(pool.card*(w*H-1)) := Nat.mul_le_mul_left _ size
    _ = (7500*pool.card)*(w*H-1) := (Nat.mul_assoc ..).symm
    _ ≤ U*(w*H-1) := Nat.mul_le_mul_right _ (pool_price A)
    _ < U*(w*H) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide +kernel)
    _ = _ := by ac_rfl

/-- Absolute caps for directly covered sorted prime pairs at widths 5/2^505
and 15/2^505. The right side is 2^1024·2^512 in both inequalities. -/
theorem covered (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    1500*(hits 5).card<U*H ∧ 500*(hits 15).card<U*H := by
  have a := total A bt (Or.inl rfl : 5=5 ∨ 5=15)
  have b := total A bt (Or.inr rfl : 15=5 ∨ 15=15)
  omega

end PrimeFactors.FixedRatioCoveredDenominator
