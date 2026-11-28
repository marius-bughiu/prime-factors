import PrimeFactors.FixedRatioFirstLabelPopulation
import PrimeFactors.FixedRatioShiftedCounts
import PrimeFactors.FixedRatioShiftedMembership

/-!
# First genuine sums by rank in the fixed 3:2 bands

Count distinct prime pairs reaching their genuine multiplier-six sum between two
one-based ranks. The ranks count all consecutive integers in the public trace
enclosure. The single Selberg estimate controls all translated windows.
-/
namespace PrimeFactors.FixedRatioRankPopulation

open Finset FixedRatioBandRanks
open QuotientStripFixedRationalPrimeBand (hits hit_spec)
open MeanSquarePrimePartners (SelbergEstimate)
open FixedRatioBandPopulationShare (RangeTable)
open FixedRatioShiftedPrimeSlabs (good partners shellOffsets selectedPairs)
open FixedRatioShiftedMembership (side)
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] hits good selectedPairs InteriorBatchPopulation.interior

/-- Covered pairs whose first genuine label is after rank L and at or before rank T. -/
noncomputable def slice (w L T : ℕ) : Finset (ℕ×ℕ) :=
  (hits w).filter fun z => (L:ℤ)<position z.1 z.2 w ∧ position z.1 z.2 w≤(T:ℤ)

theorem mem_slice {w L T p q : ℕ} : (p,q)∈slice w L T ↔
    (p,q)∈hits w ∧ (L:ℤ)<position p q w ∧ position p q w≤(T:ℤ) := mem_filter

/-- Mapping any slice to its public products preserves its cardinality. -/
theorem distinct_products (w L T : ℕ) :
    ((slice w L T).image (fun z => z.1*z.2)).card=(slice w L T).card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h ⟨r,s⟩ k (eqn : p*q=r*s)
  obtain ⟨pp,_,pq,_⟩ := hit_spec (mem_slice.mp (mem_coe.mp h)).1
  obtain ⟨rp,sp,rs,_⟩ := hit_spec (mem_slice.mp (mem_coe.mp k)).1
  obtain ⟨rfl,rfl⟩ := ordered_semiprime_pair_unique rp sp rs.le pq.le pp.one_lt eqn
  rfl

theorem anchor_count (A : RangeTable) : 2^1009<InteriorBatchPopulation.interior.card :=
  FixedRatioFirstLabelPopulation.anchor_count A

/-- The anchor interval is large enough to retain more than 2^1009 good
primes after discarding the exceptions from every translated window. -/
theorem good_supply (estimate : SelbergEstimate) (A : RangeTable) : 2^1009<good.card := by
  have all := FixedRatioFirstLabelPopulation.anchor_supply A
  have small := FixedRatioShiftedPrimeSlabs.bad_count estimate
  have left := card_le_card_sdiff_add_card (s:=InteriorBatchPopulation.interior)
    (t:=FixedRatioShiftedPrimeSlabs.bad)
  rw [good]
  omega

/-- Each good anchor supplies 2^501 distinct prime partners per selected cell. -/
theorem shell_lower {w m n L T B : ℕ} (estimate : SelbergEstimate)
    (supply : 2^1009<InteriorBatchPopulation.interior.card) (many : B<good.card) (mn : m<n) (cap : n≤1152)
    (row : ∀ {p q : ℕ} {j : ℤ}, p∈InteriorBatchPopulation.interior → q∈partners j p →
      side m n j → (p,q)∈slice w L T) :
    B*(2*(n-m)*2^501)<(slice w L T).card := by
  have select := FixedRatioShiftedPrimeSlabs.all_selected estimate supply _
    (FixedRatioShiftedPrimeSlabs.shell_subset (m:=m) cap)
  rw [FixedRatioShiftedPrimeSlabs.shell_card] at select
  have diff : 0<n-m := by omega
  have pos : 0<2*(n-m)*2^501 := by positivity
  apply ((Nat.mul_lt_mul_of_pos_right many pos).trans_le select).trans_le
  apply card_le_card
  rintro ⟨p,q⟩ qm
  obtain ⟨pm,j,jm,pair⟩ := FixedRatioShiftedPrimeSlabs.mem_selectedPairs.mp qm
  rw [good,mem_sdiff] at pm
  exact row pm.1 pair (FixedRatioShiftedPrimeSlabs.mem_shellOffsets.mp jm)

private theorem counts_from_good {b : ℕ} (estimate : SelbergEstimate)
    (supply : 2^1009<InteriorBatchPopulation.interior.card) (many : 2^b<good.card)
    {w : ℕ} (width : w=5 ∨ w=15) :
    2^(b+502)<(slice w 0 1).card ∧ 2^(b+507)<(slice w 0 586).card ∧
    2^(b+508)<(slice w 51200 84261).card ∧ 2^(b+509)<(slice 15 524288 758346).card := by
  simp only [pow_add]
  refine ⟨?_,?_,?_,?_⟩
  · rw [show (2:ℕ)^502=2*(1-0)*2^501 by decide +kernel]
    apply shell_lower estimate supply many (by decide) (by decide)
    intro p q j pm qm jm
    obtain ⟨hit,eqn⟩ := FixedRatioShiftedMembership.first pm qm jm width
    exact mem_slice.mpr ⟨hit,by omega,by omega⟩
  · rw [show (2:ℕ)^507=2*(32-0)*2^501 by decide +kernel]
    apply shell_lower estimate supply many (by decide) (by decide)
    exact fun pm qm jm => mem_slice.mpr (FixedRatioShiftedMembership.early pm qm jm width)
  · rw [show (2:ℕ)^508=2*(384-320)*2^501 by decide +kernel]
    apply shell_lower estimate supply many (by decide) (by decide)
    exact fun pm qm jm => mem_slice.mpr (FixedRatioShiftedMembership.middle pm qm jm width)
  · rw [show (2:ℕ)^509=2*(1152-1024)*2^501 by decide +kernel]
    apply shell_lower estimate supply many (by decide) (by decide)
    exact fun pm qm jm => mem_slice.mpr (FixedRatioShiftedMembership.late pm qm jm)

/-- The first interval is contained in the early interval. The middle and late
intervals are separated from the early interval and from each other. -/
theorem rank_counts_of_supply (estimate : SelbergEstimate)
    (supply : 2^1009<InteriorBatchPopulation.interior.card) {w : ℕ} (width : w=5 ∨ w=15) :
    2^1510<(slice w 0 1).card ∧ 2^1515<(slice w 0 586).card ∧
    2^1516<(slice w 51200 84261).card ∧ 2^1517<(slice 15 524288 758346).card :=
  counts_from_good (b:=1008) estimate supply (FixedRatioShiftedPrimeSlabs.simultaneous estimate supply).1 width

/-- Keeping the Table 14 margin doubles all four lower bounds on distinct products. -/
theorem rank_counts_strong (estimate : SelbergEstimate) (A : RangeTable) {w : ℕ} (width : w=5 ∨ w=15) :
    2^1511<(slice w 0 1).card ∧ 2^1516<(slice w 0 586).card ∧
    2^1517<(slice w 51200 84261).card ∧ 2^1518<(slice 15 524288 758346).card :=
  counts_from_good (b:=1009) estimate (anchor_count A) (good_supply estimate A) width

/-- Table 14 supplies the fixed prime population. RH enters through the
published Selberg estimate at this single scale. -/
theorem rank_counts (estimate : SelbergEstimate) (A : RangeTable) {w : ℕ} (width : w=5 ∨ w=15) :
    2^1510<(slice w 0 1).card ∧ 2^1515<(slice w 0 586).card ∧
    2^1516<(slice w 51200 84261).card ∧ 2^1517<(slice 15 524288 758346).card :=
  rank_counts_of_supply estimate (anchor_count A) width

end PrimeFactors.FixedRatioRankPopulation
