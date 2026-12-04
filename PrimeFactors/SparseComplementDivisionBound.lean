import PrimeFactors.TruncatedBinaryCarryPositions

/-! # Width-independent size of a sparse-complement trial menu

The low word bounds the positions of all unknown bits in an odd complement
of weight at most four, when its partner also has weight at most four.
Only one integer is tested for each selected set of interior positions.
This counts trial divisions, whose operand length still grows with the input. -/

namespace PrimeFactors.SparseComplementDivisionBound

open Finset BinaryCarryLocalization TruncatedBinaryCarryPositions
open private PrimeFactors.SparseProductPositions.zero_mem from PrimeFactors.SparseProductPositions

noncomputable def pool (N h w : ℕ) : Finset ℕ :=
  allowed N h (4*w) ∩ Ico 1 (h-1)

def slots (c w : ℕ) : ℕ :=
  let D := 4*w-c
  (c-1)*(D+1)+(D-2)

/-- The interval under bit zero is omitted. Clipping the cutoff interval
at the excluded top bit leaves at most D-2 additional positions. -/
theorem pool_card {N h : ℕ} (odd : Odd N) (width : 0<h) (w : ℕ) :
    (pool N h w).card ≤ slots (bits (N%2^h)).card w := by
  let B := bits (N%2^h)
  let D := 4*w-B.card
  let above := (B.erase 0).biUnion fun b => Icc (b-D) b
  have zero : 0∈B := by
    change 0∈bits (N%2^h)
    rw [bits_mod]
    exact mem_filter.mpr ⟨PrimeFactors.SparseProductPositions.zero_mem odd,width⟩
  have sub : pool N h w ⊆ above ∪ Ico (h+1-D) (h-1) := by
    intro i hi
    obtain ⟨inside,clipped⟩ := mem_inter.mp hi
    obtain ⟨lo,upper⟩ := mem_Ico.mp clipped
    rcases (mem_allowed.mp inside).2 with shown|edge
    · obtain ⟨b,hb,lower,cap⟩ := SparseProductPositions.mem_positions.mp shown
      apply mem_union_left
      exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨by omega,hb⟩,mem_Icc.mpr ⟨by dsimp [D,B]; omega,lower⟩⟩
    · exact mem_union_right _ (mem_Ico.mpr ⟨by dsimp [D,B]; omega,upper⟩)
  have boxes : above.card ≤ (B.erase 0).card*(D+1) := by
    apply card_biUnion_le_card_mul
    intro i _
    rw [Nat.card_Icc]
    omega
  rw [card_erase_of_mem zero] at boxes
  have bound := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ico] at bound
  change (pool N h w).card ≤ (B.card-1)*(D+1)+(D-2)
  omega

noncomputable def row (N h w : ℕ) : Finset (Finset ℕ) :=
  if (bits (N%2^h)).card≤4*w then (pool N h w).powersetCard (w-1) else ∅

noncomputable def menu (N h : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 4).biUnion (row N h)

theorem mem_row {N h w : ℕ} {S : Finset ℕ} :
    S∈row N h w ↔ (bits (N%2^h)).card≤4*w ∧ S⊆pool N h w ∧ S.card=w-1 := by
  unfold row
  split <;> simp_all [mem_powersetCard]

theorem row_card (N h w : ℕ) :
    (row N h w).card = if (bits (N%2^h)).card≤4*w then (pool N h w).card.choose (w-1) else 0 := by
  unfold row
  split <;> simp only [card_powersetCard,card_empty]

theorem menu_card (N h : ℕ) : (menu N h).card=∑ w∈Icc 1 4, (row N h w).card := by
  apply card_biUnion
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro S a b
  have ai := (mem_row.mp a).2.2
  have bj := (mem_row.mp b).2.2
  have pi := (mem_Icc.mp hi).1
  have pj := (mem_Icc.mp hj).1
  omega

noncomputable def countBound (c : ℕ) : ℕ :=
  ∑ w∈Icc 1 4, if c≤4*w then (slots c w).choose (w-1) else 0

theorem menu_bound {N h : ℕ} (odd : Odd N) (width : 0<h) :
    (menu N h).card ≤ countBound (bits (N%2^h)).card := by
  rw [menu_card]
  apply sum_le_sum
  intro w _
  rw [row_card]
  split
  · exact Nat.choose_le_choose _ (pool_card odd width w)
  · exact le_rfl

/-- A word with more than 16 set bits fails even the largest weight budget. -/
theorem bound_zero {c : ℕ} (large : 16<c) : countBound c=0 := by
  apply sum_eq_zero
  intro w hw
  have := (mem_Icc.mp hw).2
  exact if_neg (by omega)

/-- The maximum is reached only at eight occupied product bits. -/
theorem bound_max (c : ℕ) : countBound c≤53067 ∧ (countBound c=53067 ↔ c=8) := by
  by_cases small : c<17
  · have table : ∀ i : Fin 17, countBound i≤53067 ∧ (countBound i=53067 ↔ (i:ℕ)=8) := by
      decide +kernel
    exact table ⟨c,small⟩
  · rw [bound_zero (by omega)]
    omega

theorem division_bound {N h : ℕ} (odd : Odd N) (width : 0<h) : (menu N h).card≤53067 :=
  (menu_bound odd width).trans (bound_max _).1

private theorem below_half {h x : ℕ} (width : 2≤h) (odd : Odd x) (le : x≤2^(h-1)) :
    x<2^(h-1) := by
  have gap : ∃ t, h-1=1+t := ⟨h-2,by omega⟩
  obtain ⟨t,ht⟩ := gap
  have strict : x≠2^(h-1) := by
    intro eq
    rw [eq,ht,pow_add,pow_one] at odd
    obtain ⟨k,hk⟩ := odd
    omega
  omega

/-- Every promised odd gap is represented by its actual set of remaining
bits, including a gap of one, for which the set is empty. -/
theorem complete {h x y : ℕ} (width : 2≤h) (ox : Odd x) (oy : Odd y)
    (halfX : x≤2^(h-1)) (halfY : y≤2^(h-1))
    (wx : (bits x).card≤4) (wy : (bits y).card≤4) :
    (bits x).erase 0 ∈ menu ((2^h-x)*(2^h-y)) h := by
  let N := (2^h-x)*(2^h-y)
  let w := (bits x).card
  have zero := PrimeFactors.SparseProductPositions.zero_mem ox
  have wp : 0<w := card_pos.mpr ⟨0,zero⟩
  have short := below_half width ox halfX
  have large := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le h 1)
  have xh := short.trans_le large
  have yh := (below_half width oy halfY).trans_le large
  have terms : (bits x).card*(bits y).card≤4*w := by
    simpa only [w,Nat.mul_comm 4] using Nat.mul_le_mul_left (bits x).card wy
  have visible := (pairs (complement_modEq xh.le yh.le) terms).1
  have includes := complement_coverage ox oy xh yh terms
  apply mem_biUnion.mpr
  refine ⟨w,mem_Icc.mpr ⟨wp,wx⟩,mem_row.mpr ⟨visible,?_,card_erase_of_mem zero⟩⟩
  intro i hi
  obtain ⟨nonzero,bit⟩ := mem_erase.mp hi
  have power := Nat.two_pow_le_of_mem_bitIndices (by simpa only [bits,List.mem_toFinset] using bit)
  have top := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (power.trans_lt short)
  exact mem_inter.mpr ⟨includes (mem_union_left _ bit),mem_Ico.mpr ⟨by omega,top⟩⟩

/-- Reinstating the fixed low bit recovers the gap from its selected subset. -/
theorem reconstruct {x : ℕ} (odd : Odd x) : (∑ i∈(bits x).erase 0, (2:ℕ)^i)+1=x := by
  have zero := PrimeFactors.SparseProductPositions.zero_mem odd
  simpa only [pow_zero,bits,twoPowSum_toFinset_bitIndices] using
    sum_erase_add (bits x) (fun i => (2:ℕ)^i) zero

/-- This low word witnesses the exact size of the menu independently of
whether any particular trial word divides an input with this residue. -/
noncomputable def witnessBits : Finset ℕ := {0,10,24,38,52,66,80,94}
noncomputable def witnessWord : ℕ := ∑ i∈witnessBits, 2^i

theorem witness_bits : bits (witnessWord%2^128)=witnessBits := by
  have small : witnessWord<2^128 := Nat.geomSum_lt (by decide)
    (by decide +kernel : ∀ i∈witnessBits, i<128)
  rw [Nat.mod_eq_of_lt small]
  exact toFinset_bitIndices_twoPowSum _

theorem witness_pools : (pool witnessWord 128 2).card=7 ∧
    (pool witnessWord 128 3).card=37 ∧ (pool witnessWord 128 4).card=69 := by
  simp only [pool,allowed,SparseProductPositions.positions,witness_bits]
  decide +kernel

theorem attained : (menu witnessWord 128).card=53067 := by
  obtain ⟨two,three,four⟩ := witness_pools
  have eight : witnessBits.card=8 := by decide +kernel
  have rowSize (w : ℕ) : (row witnessWord 128 w).card =
      if 8≤4*w then (pool witnessWord 128 w).card.choose (w-1) else 0 := by
    rw [row_card,witness_bits,eight]
  rw [menu_card,show Icc 1 4=({1,2,3,4}:Finset ℕ) by decide]
  norm_num [rowSize,two,three,four]
  decide +kernel

end PrimeFactors.SparseComplementDivisionBound
