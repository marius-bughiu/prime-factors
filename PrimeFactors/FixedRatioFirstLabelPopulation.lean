import PrimeFactors.FixedRatioPrimePartnerCap
import PrimeFactors.FixedRatioBandRanks
import PrimeFactors.FixedRatioBandPopulationShare
import PrimeFactors.MeanSquarePrimePartners

/-!
# How many genuine sums are first in the narrow 3:2 band?

The Selberg mean-square bound allows exceptional smaller primes. Its good
pairs lie just above the 3:2 center and the genuine sum comes first even
before congruence screening. The independent macroscopic count of smaller
primes can be supplied directly or deduced from the unconditional theta table.
-/
namespace PrimeFactors.FixedRatioFirstLabelPopulation

open Finset MixedPrefixSample FixedRatioBandRanks
open QuotientStripFixedRationalPrimeBand (hits mem_hits radius labels hit_spec)
open InteriorBatchPopulation (U firstPrimes)
open MeanSquarePrimePartners (SelbergEstimate poor partners H)
open scoped Classical

set_option exponentiation.threshold 4096
attribute [local irreducible] hits eligible primes ordered sample InteriorBatchPopulation.interior partners poor

/-- All eligible pairs in the fixed narrow band whose actual (3,2) sum is
the first integer in the row. -/
noncomputable def firstPairs := (hits 5).filter fun z => position z.1 z.2 5=1

/-- Distinct input products represented by those pairs. -/
noncomputable def firstProducts := firstPairs.image fun z => z.1*z.2

/-- Every partner used by the mean-square estimate lies in this narrow band
and supplies the actual first label. -/
theorem first_of_partner {p q : ℕ} (hp : p∈InteriorBatchPopulation.interior) (hq : q∈partners p) :
    (p,q)∈firstPairs ∧ ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 5 := by
  have c := MeanSquarePrimePartners.first_label hp hq
  rw [InteriorBatchPopulation.interior,firstPrimes,mem_filter,mem_Icc] at hp
  obtain ⟨⟨pl,ph⟩,pp⟩ := hp
  rw [partners,MeanSquarePrimePartners.window,mem_filter] at hq
  obtain ⟨_,qp,low,high⟩ := hq
  simp only [MeanSquarePrimePartners.center] at low high
  have left : 3*p<2*q := by exact_mod_cast (show 3*(p:ℝ)<2*q by linarith only [low])
  have right : 2*q≤3*p+2*H+2 := by
    have h : 2*(q:ℝ)≤3*(p:ℝ)+2*(H:ℝ)+2 := by
      convert mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ)≤2) using 1
      ring
    exact_mod_cast h
  have xlo : X≤p := (by decide +kernel : X≤79*(U/128)).trans pl
  have qlo : 117*(U/128)≤q := by omega
  have pq : p<q := by omega
  have qcap : q<2*X := by
    have := (by decide +kernel : 3*(82*(U/128))+2*H+2<2*(2*X))
    omega
  have full := (by decide +kernel : 2*X^2≤(79*(U/128))*(117*(U/128))).trans (Nat.mul_le_mul pl qlo)
  have el : (p,q)∈eligible := by
    have member {v : ℕ} (lo : X≤v) (hi : v<2*X) (pr : v.Prime) : v∈primes := by
      rw [primes]; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,pr⟩
    rw [eligible,sample]
    exact mem_filter.mpr ⟨mem_ordered.mpr ⟨member xlo (pq.trans qcap) pp,member (xlo.trans pq.le) qcap qp,
      pq.ne,full,trivial⟩,pq⟩
  have lowerP : (2:ℝ)^1023≤p := by exact_mod_cast xlo
  have pos : (0:ℝ)<p := by exact_mod_cast pp.pos
  have hit : (p,q)∈hits 5 := by
    apply mem_hits.mpr
    refine ⟨el,(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩ <;>
      norm_num [radius,H] at high ⊢ <;> linarith only [high,low,lowerP]
  have zpos : 0<3*p+2*q := by omega
  have after := ceilSqrt_le_iff.mp c.le
  have before : (3*p+2*q-1)^2<24*(p*q) := by
    apply Nat.lt_of_not_ge
    intro late
    have earlier := ceilSqrt_le_iff.mpr late
    omega
  have rank := position_of_offset (k:=0) hit (Or.inl rfl) (by simpa using zpos)
    (Nat.zero_le _) (by simpa using before) (by simpa using after)
  exact ⟨mem_filter.mpr ⟨hit,by simpa using rank.1⟩,rank.2⟩

attribute [local irreducible] firstPairs firstProducts

/-- Ordered prime factorization makes the map to products injective. -/
theorem distinct_products : firstProducts.card=firstPairs.card := by
  rw [firstProducts]
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h ⟨r,s⟩ k (eqn : p*q=r*s)
  rw [Finset.mem_coe,firstPairs,mem_filter] at h k
  obtain ⟨pp,_,pq,_⟩ := hit_spec h.1
  obtain ⟨rp,sp,rs,_⟩ := hit_spec k.1
  obtain ⟨rfl,rfl⟩ := ordered_semiprime_pair_unique rp sp rs.le pq.le pp.one_lt eqn
  rfl

/-- The only short-interval assumption is the one Selberg integral. The
size of the interval of smaller primes is stated separately. -/
theorem many_first (estimate : SelbergEstimate) (primeCount : 2^1009<InteriorBatchPopulation.interior.card) :
    2^1509<firstProducts.card := by
  let good := InteriorBatchPopulation.interior \ poor
  have exceptions := MeanSquarePrimePartners.exceptional_count estimate
  have total := card_le_card_sdiff_add_card (s:=InteriorBatchPopulation.interior) (t:=poor)
  have enough : 2^1008<good.card := by dsimp only [good]; omega
  have supply (p : ℕ) (pm : p∈good) : 2^501≤(partners p).card := by
    obtain ⟨inside,out⟩ := mem_sdiff.mp pm
    apply Nat.le_of_not_gt
    intro insufficient
    rw [poor] at out
    exact out (mem_filter.mpr ⟨inside,insufficient⟩)
  have count : (2:ℕ)^1509<(good.sigma partners).card := calc
    _ = 2^1008*2^501 := by decide +kernel
    _ < good.card*2^501 := Nat.mul_lt_mul_of_pos_right enough (by positivity)
    _ = ∑ _p∈good, 2^501 := by simp
    _ ≤ ∑ p∈good, (partners p).card := sum_le_sum supply
    _ = _ := (card_sigma ..).symm
  rw [distinct_products]
  apply count.trans_le (card_le_card_of_injOn (s:=good.sigma partners) (fun z => (z.1,z.2)) ?_ ?_)
  · intro z zm
    obtain ⟨g,q⟩ := mem_sigma.mp zm
    exact (first_of_partner (mem_sdiff.mp g).1 q).1
  · rintro ⟨p,q⟩ _ ⟨r,s⟩ _ eqn
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
    rfl

open FixedRatioBandUnconditionalIntervals FixedRatioBandPopulationShare in
/-- The unconditional Table 14 endpoints supply the macroscopic prime count. -/
theorem anchor_supply (A : RangeTable) : 2^1009+2^554<InteriorBatchPopulation.interior.card := by
  let a := 79*(U/128)
  let b := 82*(U/128)
  have l : (2:ℝ)^1023≤a := by norm_num [a,U]
  have h : (b:ℝ)≤(2:ℝ)^1024 := by norm_num [b,U]
  have ord : (a:ℝ)≤b := by norm_num [a,b,U]
  have diff := interval_count_of_bounds ((by positivity : (0:ℝ)<2^1023).trans_le l)
    ord (by exact_mod_cast h) (A _ l (ord.trans h)) (A _ (l.trans ord) h)
  have within : FixedRatioBandUnconditionalIntervals.segment a b⊆InteriorBatchPopulation.interior := by
    intro q qm
    obtain ⟨pr,ql,qh⟩ := segment_spec qm
    rw [InteriorBatchPopulation.interior,firstPrimes]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast ql.le,by exact_mod_cast qh⟩,pr⟩
  have numeric : ((2:ℝ)^1009+2^554)*710≤(1-2/10^12)*b-(1+2/10^12)*a := by norm_num [a,b,U]
  have cards := lt_of_mul_lt_mul_right (numeric.trans_lt diff) (by norm_num : (0:ℝ)≤710)
  exact (show 2^1009+2^554<(FixedRatioBandUnconditionalIntervals.segment a b).card by exact_mod_cast cards).trans_le (card_le_card within)

theorem anchor_count (A : FixedRatioBandPopulationShare.RangeTable) : 2^1009<InteriorBatchPopulation.interior.card :=
  (Nat.le_add_right _ _).trans_lt (anchor_supply A)

/-- The Selberg estimate supplies the separate short-interval input. -/
theorem many_first_of_table (estimate : SelbergEstimate) (A : FixedRatioBandPopulationShare.RangeTable) :
    2^1509<firstProducts.card := many_first estimate (anchor_count A)

/-- An elementary upper bound for the fraction of eligible pairs whose
unscreened first integer in the narrow band is the genuine sum. -/
theorem first_upper : 2^487*firstPairs.card<eligible.card := by
  have sub : firstPairs ⊆ hits 15 := by
    rintro ⟨p,q⟩ hm
    rw [firstPairs,mem_filter] at hm
    obtain ⟨el,lo,hi⟩ := mem_hits.mp hm.1
    exact mem_hits.mpr ⟨el,(by norm_num [radius] : (3:ℝ)/2-radius 15≤3/2-radius 5).trans lo,
      hi.trans (by norm_num [radius])⟩
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt FixedRatioPrimePartnerCap.elementary.2

/-- The first-label share is above 2⁻⁵¹⁷ under the stated mean-square and
theta estimates, and below 2⁻⁴⁸⁷ by the elementary prime-partner bound. -/
theorem first_fraction (estimate : SelbergEstimate) (A : FixedRatioBandPopulationShare.RangeTable) :
    eligible.card<2^517*firstPairs.card ∧ 2^487*firstPairs.card<eligible.card := by
  have supply := many_first_of_table estimate A
  rw [distinct_products] at supply
  refine ⟨(FixedRatioBandPopulationShare.eligible_size A).2.trans_le ?_,first_upper⟩
  exact (by decide +kernel : 2^2026=2^517*2^1509).trans_le (Nat.mul_le_mul_left _ supply.le)

end PrimeFactors.FixedRatioFirstLabelPopulation
