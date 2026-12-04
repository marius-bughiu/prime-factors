import PrimeFactors.SparseFactorWeightPopulation
import PrimeFactors.SquareRootPhasePopulation

/-! # Frequency of sparse complements at the 1024-bit endpoint

For an eligible prime p the gap 2^1024−p is odd and strictly less than
2^1023. Only the units bit is fixed. Each choice from positions 1 through
1022 determines at most one such prime. -/
namespace PrimeFactors.SparseComplementPopulation

open Finset MixedPrefixSample BinaryCarryLocalization
open private PrimeFactors.SparseProductPositions.zero_mem PrimeFactors.SparseProductPositions.within_width
  from PrimeFactors.SparseProductPositions
open private PrimeFactors.SingleBasePopulation.eligible_props PrimeFactors.SingleBasePopulation.prime_props
  PrimeFactors.SingleBasePopulation.half_square from PrimeFactors.SingleBasePopulation
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def gap (p : ℕ) := 2^1024-p
noncomputable def weight (p : ℕ) := (bits (gap p)).card
noncomputable def slots (w : ℕ) := ∑ j ∈ range w, (1022:ℕ).choose j

noncomputable def selected (w : ℕ) := primes.filter fun p => weight p≤w

/-- The factor limit implies a positive odd gap with no occupied bit at
position 1023. -/
theorem gap_range {p : ℕ} (mem : p∈primes) : 0<gap p ∧ gap p<X ∧ Odd (gap p) := by
  obtain ⟨pl,_,pp⟩ := PrimeFactors.SingleBasePopulation.prime_props mem
  have range := (mem_Ico.mp (mem_filter.mp mem).1).2
  have upper : 2*X=2^1024 := by decide +kernel
  have large : 2<X := by decide +kernel
  have op := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  unfold gap
  exact ⟨by omega,by omega,Nat.odd_iff.mpr (by omega)⟩

/-- Count candidate complements by the exact size of their interior support. -/
theorem single (w : ℕ) : (selected w).card ≤ slots w := by
  let recover (s : Finset ℕ) := 2^1024-(∑ i∈insert 0 s, (2:ℕ)^i)
  let family (j : ℕ) := ((Icc 1 1022).powersetCard j).image recover
  have cover : selected w ⊆ (range w).biUnion family := by
    intro p hp
    obtain ⟨prime,small⟩ := mem_filter.mp hp
    obtain ⟨_,cap,odd⟩ := gap_range prime
    have zero := PrimeFactors.SparseProductPositions.zero_mem odd
    let s := (bits (gap p)).erase 0
    have sc : s.card+1=weight p := card_erase_add_one zero
    have inside : s ⊆ Icc 1 1022 := by
      intro i hi
      obtain ⟨nonzero,bit⟩ := mem_erase.mp hi
      have up := mem_range.mp (PrimeFactors.SparseProductPositions.within_width (h:=1022) cap bit)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have restore : insert 0 s=bits (gap p) := insert_erase zero
    have bound : p≤2^1024 := by
      have pu := (mem_Ico.mp (mem_filter.mp prime).1).2
      change p<2*X at pu
      exact pu.le.trans_eq (by decide +kernel)
    have back : recover s=p := by
      rw [show recover s=2^1024-(∑ i∈insert 0 s, (2:ℕ)^i) from rfl,restore]
      rw [show (∑ i∈bits (gap p),(2:ℕ)^i)=gap p from twoPowSum_toFinset_bitIndices _]
      unfold gap
      omega
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (by omega),mem_image.mpr
      ⟨s,mem_powersetCard.mpr ⟨inside,rfl⟩,back⟩⟩
  apply (card_le_card cover).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro j _
  exact card_image_le.trans_eq (by rw [card_powersetCard,Nat.card_Icc])

theorem slot_counts : slots 3=522754 ∧ slots 4=177911294 :=
  ⟨SparseFactorWeightPopulation.slot_counts.1,SparseFactorWeightPopulation.slot_counts.2.1⟩

/-- Assignment of the two allowed prime sets in either order. -/
noncomputable def pairs (A B : Finset ℕ) := eligible.filter fun z =>
  (z.1∈A ∧ z.2∈B) ∨ (z.2∈A ∧ z.1∈B)

/-- The companion prime has no complement-weight restriction. -/
noncomputable def anyPartner (w : ℕ) := eligible.filter fun z => weight z.1≤w ∨ weight z.2≤w

/-- Either prime can take the first complement-weight limit. -/
noncomputable def both (u v : ℕ) := pairs (selected u) (selected v)

attribute [local irreducible] eligible primes ordered pairs both anyPartner

private theorem pair_cap (A B : Finset ℕ) : (pairs A B).card ≤ A.card*B.card := by
  let sort (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)
  have sub : pairs A B ⊆ (A ×ˢ B).image sort := by
    rintro ⟨p,q⟩ mem
    rw [pairs,mem_filter] at mem
    obtain ⟨_,_,lt⟩ := PrimeFactors.SingleBasePopulation.eligible_props mem.1
    rcases mem.2 with ⟨a,b⟩|⟨a,b⟩
    · exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨a,b⟩,by simp [sort,min_eq_left lt.le,max_eq_right lt.le]⟩
    · exact mem_image.mpr ⟨(q,p),mem_product.mpr ⟨a,b⟩,by simp [sort,min_eq_right lt.le,max_eq_left lt.le]⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_product ..))

theorem any_cap (w : ℕ) : (anyPartner w).card ≤ slots w*primes.card := by
  have sub : anyPartner w ⊆ pairs (selected w) primes := by
    intro z mem
    rw [anyPartner,mem_filter] at mem
    obtain ⟨p,q,_⟩ := PrimeFactors.SingleBasePopulation.eligible_props mem.1
    rw [pairs,mem_filter]
    exact ⟨mem.1,mem.2.imp (fun a => ⟨mem_filter.mpr ⟨p,a⟩,q⟩) (fun b => ⟨mem_filter.mpr ⟨q,b⟩,p⟩)⟩
  exact (card_le_card sub).trans ((pair_cap ..).trans (Nat.mul_le_mul_right _ (single w)))

theorem both_cap (u v : ℕ) : (both u v).card ≤ slots u*slots v := by
  rw [both]
  exact (pair_cap ..).trans (Nat.mul_le_mul (single u) (single v))

theorem equal_cap (w : ℕ) : 2*(both w w).card ≤ (slots w)^2 := by
  have bound := PrimeFactors.SingleBasePopulation.half_square (selected w) (both w w) (fun _ => 1)
    (by intro z h; rw [both,pairs,mem_filter] at h
        have lt := (PrimeFactors.SingleBasePopulation.eligible_props h.1).2.2
        rcases h.2 with ⟨p,q⟩|⟨q,p⟩ <;> exact ⟨p,q,lt⟩)
  exact (by simpa using bound : 2*(both w w).card ≤ (selected w).card^2).trans
    (Nat.pow_le_pow_left (single w) _)

private theorem any_fraction (e w : ℕ) (price : 41056*(2^e*slots w)≤X) :
    2^e*(anyPartner w).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  calc
    41056*(2^e*(anyPartner w).card) ≤ 41056*(2^e*(slots w*primes.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (any_cap w))
    _ = (41056*(2^e*slots w))*primes.card := by ac_rfl
    _ ≤ X*primes.card := Nat.mul_le_mul_right _ price
    _ < 41056*eligible.card := SquareRootPhasePopulation.marginal

theorem unrestricted : 2^988*(anyPartner 3).card<eligible.card ∧
    2^980*(anyPartner 4).card<eligible.card := by
  constructor
  · apply any_fraction; rw [slot_counts.1]; decide +kernel
  · apply any_fraction; rw [slot_counts.2]; decide +kernel

private theorem equal_fraction (e w : ℕ) (price : 21000000*(2^e*(slots w)^2)≤2^2046) :
    2^(e+1)*(both w w).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [pow_succ,Nat.mul_assoc (2^e)]
  exact ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (equal_cap w))).trans price).trans_lt
    ChebyshevPrimeSample.eligible_count

private theorem pair_fraction (e u v : ℕ) (price : 21000000*(2^e*(slots u*slots v))≤2^2046) :
    2^e*(both u v).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (both_cap u v))).trans price).trans_lt
    ChebyshevPrimeSample.eligible_count

private theorem same_three : 2^1984*(both 3 3).card<eligible.card := by
  have h := equal_fraction 1983 3 (by rw [slot_counts.1]; decide +kernel)
  simpa only [show 1983+1=1984 by decide] using h

private theorem three_four : 2^1975*(both 3 4).card<eligible.card := by
  apply pair_fraction; rw [slot_counts.1,slot_counts.2]; decide +kernel

private theorem same_four : 2^1967*(both 4 4).card<eligible.card := by
  have h := equal_fraction 1966 4 (by rw [slot_counts.2]; decide +kernel)
  simpa only [show 1966+1=1967 by decide] using h

theorem paired : 2^1984*(both 3 3).card<eligible.card ∧
    2^1975*(both 3 4).card<eligible.card ∧ 2^1967*(both 4 4).card<eligible.card :=
  ⟨same_three,three_four,same_four⟩

end PrimeFactors.SparseComplementPopulation
