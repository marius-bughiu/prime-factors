import PrimeFactors.FixedRatioRankPopulation
import PrimeFactors.FixedRatioCoveredDenominator

/-!
# Total unscreened rank on the directly covered prime pairs

A distance cell on either side of the 3:2 center contributes its partner
count times a quadratic lower bound on rank. Disjoint cells can be added.
This accounts for all cells up to a chosen distance cutoff.
-/
namespace PrimeFactors.FixedRatioRankAverage

open Finset FixedRatioRankPopulation FixedRatioBandRanks
open QuotientStripFixedRationalPrimeBand (hits radius)
open FixedRatioShiftedPrimeSlabs
open MeanSquarePrimePartners (SelbergEstimate)
open FixedRatioBandPopulationShare (RangeTable)
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] hits good selectedPairs partners InteriorBatchPopulation.interior

noncomputable def checks (w : ℕ) (z : ℕ×ℕ) := (position z.1 z.2 w).toNat
noncomputable def totalChecks (w : ℕ) := ∑ z∈hits w,checks w z

private noncomputable def cell (j : ℕ) := selectedPairs (shellOffsets j (j+1))

private theorem separate {i j : ℕ} (ne : i≠j) : Disjoint (cell i) (cell j) := by
  apply disjoint_left.mpr
  rintro ⟨p,q⟩ hi hj
  obtain ⟨_,a,am,u⟩ := mem_selectedPairs.mp hi
  obtain ⟨_,b,bm,v⟩ := mem_selectedPairs.mp hj
  have diff : a≠b := by
    obtain h|h := mem_shellOffsets.mp am <;> obtain k|k := mem_shellOffsets.mp bm <;> push_cast at * <;> omega
  exact disjoint_left.mp (partners_disjoint p diff) u v

private theorem price {p q j w n : ℕ} (pair : (p,q)∈cell j) (width : w=5 ∨ w=15)
    (jn : j<n) (cap : n≤1152)
    (within : (n:ℝ)*(2^512+1)≤(79*(2^1024/128))*radius w) :
    (p,q)∈hits w ∧ j^2/2+1≤checks w (p,q) := by
  obtain ⟨hp,i,im,hq⟩ := mem_selectedPairs.mp pair
  have pm := (mem_sdiff.mp (by simpa only [good] using hp)).1
  have jn' : (j:ℝ)+1≤n := by exact_mod_cast jn
  have enough : ((j+1:ℕ):ℝ)*(2^512+1)≤(79*(2^1024/128))*radius w := by
    push_cast
    exact (mul_le_mul_of_nonneg_right jn' (by positivity)).trans within
  have low : 2*2^1024*(j^2/2) ≤ (j*(2^512+1))^2 := by
    have L := Nat.div_mul_le_self (j^2) 2
    have M := Nat.mul_le_mul_left (2^1024) L
    calc _ ≤ 2^1024*j^2 := by simpa only [mul_assoc,mul_left_comm,mul_comm] using M
         _ ≤ _ := by
            rw [mul_pow]
            simpa only [mul_comm] using
              Nat.mul_le_mul_right (j^2) (by decide +kernel : (2:ℕ)^1024≤(2^512+1)^2)
  have high : 4*((j+1)*(2^512+1))^2<7*2^1024*758346 := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (jn.trans_le cap)) 2)).trans_lt
      FixedRatioRankGeometry.shell_constants.2.2.2.2
  obtain ⟨inc,rank,_⟩ := FixedRatioShiftedMembership.row pm hq (mem_shellOffsets.mp im) width
    (jn.trans_le cap) enough low high
  exact ⟨inc,by change j^2/2+1≤(position p q w).toNat; omega⟩

attribute [local irreducible] cell checks totalChecks shellOffsets

private theorem cell_card (estimate : SelbergEstimate) (A : RangeTable) {j : ℕ}
    (cap : j+1≤1152) : good.card*(2*2^501)≤(cell j).card := by
  have pop := all_selected estimate (anchor_count A) (shellOffsets j (j+1)) (shell_subset cap)
  rw [shell_card] at pop
  rw [cell]
  simpa only [Nat.add_sub_cancel_left,mul_one] using pop

private theorem cell_total {n w j : ℕ} (estimate : SelbergEstimate) (A : RangeTable)
    (width : w=5 ∨ w=15) (jn : j<n) (cap : n≤1152)
    (within : (n:ℝ)*(2^512+1)≤(79*(2^1024/128))*radius w) :
    good.card*(2*2^501)*(j^2/2+1)≤∑ z∈cell j,checks w z := by
  apply (Nat.mul_le_mul_right _ (cell_card estimate A (jn.trans_le cap))).trans
  calc _ = ∑ _z∈cell j,(j^2/2+1) := by simp
       _ ≤ _ := by
          apply sum_le_sum
          rintro ⟨p,q⟩ qm
          exact (price qm width jn cap within).2

private theorem cells_inside {n w : ℕ} (width : w=5 ∨ w=15) (cap : n≤1152)
    (within : (n:ℝ)*(2^512+1)≤(79*(2^1024/128))*radius w) :
    (range n).biUnion cell ⊆ hits w := by
  rintro ⟨p,q⟩ qm
  obtain ⟨j,jm,pair⟩ := mem_biUnion.mp qm
  exact (price pair width (mem_range.mp jm) cap within).1

/-- Sum the guaranteed rank contribution from both signs for every cell. -/
theorem weighted {n w : ℕ} (estimate : SelbergEstimate) (A : RangeTable)
    (width : w=5 ∨ w=15) (cap : n≤1152)
    (within : (n:ℝ)*(2^512+1)≤(79*(2^1024/128))*radius w) :
    good.card*(2*2^501)*(∑ j∈range n,(j^2/2+1))≤totalChecks w := by
  rw [Finset.mul_sum,totalChecks]
  calc _ ≤ ∑ j∈range n,∑ z∈cell j,checks w z :=
         sum_le_sum fun j jm => cell_total estimate A width (mem_range.mp jm) cap within
       _ = ∑ z∈(range n).biUnion cell,checks w z := (sum_biUnion (fun _ _ _ _ ne => separate ne)).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (cells_inside width cap within) (fun _ _ _ => Nat.zero_le _)

/-- Exact quadratic rank sums used for the two fixed radii. -/
theorem numerical_weights :
    (∑ j∈range 394,(j^2/2+1))=10155350 ∧ (∑ j∈range 1152,(j^2/2+1))=254473152 := by
  decide +kernel

private theorem rescale {k d c M h g t : ℕ} (numerator : g≤t) (denominator : c*h<M)
    (kp : 0<k) (factor : k*M≤c*(d*g)) : k*h<d*t := by
  have scaled : c*(k*h)<c*(d*t) := calc
    _ = k*(c*h) := by ac_rfl
    _ < k*M := Nat.mul_lt_mul_of_pos_left denominator kp
    _ ≤ c*(d*g) := factor
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ numerator)
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- Exact rational lower bounds for the mean on the uniform directly covered
population at each radius. Cross multiplication keeps all counts integral. -/
theorem mean_fraction (estimate : SelbergEstimate) (A : RangeTable)
    (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    1904128125*(hits 5).card<4194304*totalChecks 5 ∧
    497017875*(hits 15).card<131072*totalChecks 15 := by
  obtain ⟨narrowCap,wideCap⟩ := FixedRatioCoveredDenominator.covered A bt
  have goodCount := (good_supply estimate A).le
  have narrow := weighted (n:=394) estimate A (Or.inl rfl) (by decide)
    (by norm_num [radius])
  have wide := weighted (n:=1152) estimate A (Or.inr rfl) (by decide)
    (by norm_num [radius])
  rw [numerical_weights.1] at narrow
  rw [numerical_weights.2] at wide
  have base := Nat.mul_le_mul_right (2*2^501) goodCount
  exact ⟨rescale ((Nat.mul_le_mul_right _ base).trans narrow) narrowCap (by decide) (by decide +kernel),
    rescale ((Nat.mul_le_mul_right _ base).trans wide) wideCap (by decide) (by decide +kernel)⟩

/-- Counting all integer labels through the first genuine one, the mean exceeds
453 for radius 5/2^505 and 3,791 for radius 15/2^505. -/
theorem mean (estimate : SelbergEstimate) (A : RangeTable)
    (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    453*(hits 5).card<totalChecks 5 ∧ 3791*(hits 15).card<totalChecks 15 := by
  obtain ⟨narrow,wide⟩ := mean_fraction estimate A bt
  constructor
  · have lower := Nat.mul_le_mul_right (hits 5).card
      (by decide : 4194304*453≤1904128125)
    rw [Nat.mul_assoc] at lower
    exact Nat.lt_of_mul_lt_mul_left (lower.trans_lt narrow)
  · have lower := Nat.mul_le_mul_right (hits 15).card
      (by decide : 131072*3791≤497017875)
    rw [Nat.mul_assoc] at lower
    exact Nat.lt_of_mul_lt_mul_left (lower.trans_lt wide)

end PrimeFactors.FixedRatioRankAverage
