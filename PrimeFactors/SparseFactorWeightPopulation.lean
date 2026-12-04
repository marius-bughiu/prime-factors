import PrimeFactors.PublicSparseCarryMenu
import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.ThetaResidues

/-! # Frequency of sparse binary factors in the full-width prime sample

The top and units bits are fixed. The remaining support determines the
integer uniquely and uses at most w−2 of the 1022 interior positions. -/
namespace PrimeFactors.SparseFactorWeightPopulation

open Finset MixedPrefixSample BinaryCarryLocalization
open private PrimeFactors.SparseProductPositions.zero_mem PrimeFactors.SparseProductPositions.top_mem
  PrimeFactors.SparseProductPositions.within_width PrimeFactors.SparseProductPositions.word
  from PrimeFactors.SparseProductPositions
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- Binary support limits on the two primes, in either assignment. -/
def Promise (a b p q : ℕ) : Prop :=
  ((bits p).card≤a ∧ (bits q).card≤b) ∨ ((bits q).card≤a ∧ (bits p).card≤b)

noncomputable def hits (a b : ℕ) := eligible.filter fun z => Promise a b z.1 z.2
noncomputable def orderedHits (a b : ℕ) :=
  (ordered fun _ => True).filter fun z => Promise a b z.1 z.2

noncomputable def slots (w : ℕ) : ℕ := ∑ j ∈ range (w-2+1), (1022:ℕ).choose j

private noncomputable def smallPrimes (w : ℕ) := primes.filter fun p => (bits p).card≤w

private theorem single {w : ℕ} : (smallPrimes w).card ≤ slots w := by
  let family (j : ℕ) := ((Icc 1 1022).powersetCard j).image (PrimeFactors.SparseProductPositions.word 1023)
  have sub : smallPrimes w ⊆ (range (w-2+1)).biUnion family := by
    intro p hp
    rw [smallPrimes,mem_filter,primes,mem_filter,mem_Ico] at hp
    obtain ⟨⟨⟨lo,upper⟩,pp⟩,weight⟩ := hp
    have xl : 2<X := by decide +kernel
    have odd := pp.odd_of_ne_two (xl.trans_le lo).ne'
    have hi : p<2^(1023+1) := upper.trans_eq (by decide +kernel)
    have fixed : ({0,1023} : Finset ℕ) ⊆ bits p := by
      intro i h
      rcases (show i=0 ∨ i=1023 by simpa only [mem_insert,mem_singleton] using h) with rfl|rfl
      · exact PrimeFactors.SparseProductPositions.zero_mem odd
      · exact PrimeFactors.SparseProductPositions.top_mem lo hi
    let s := bits p \ {0,1023}
    have card : s.card=(bits p).card-2 := by rw [show s=bits p \ {0,1023} from rfl,card_sdiff fixed]; simp
    have interior : s ⊆ Icc 1 1022 := by
      intro i h
      obtain ⟨ib,missing⟩ := mem_sdiff.mp h
      simp only [mem_insert,mem_singleton,not_or] at missing
      have up := mem_range.mp (PrimeFactors.SparseProductPositions.within_width hi ib)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have restore : insert 0 (insert 1023 s)=bits p := by
      have e0 := fixed (by simp : 0∈({0,1023}:Finset ℕ))
      have et := fixed (by simp : 1023∈({0,1023}:Finset ℕ))
      ext i
      by_cases zero : i=0 <;> by_cases top : i=1023 <;> simp_all [s]
    apply mem_biUnion.mpr
    refine ⟨s.card,mem_range.mpr (by omega),mem_image.mpr
      ⟨s,mem_powersetCard.mpr ⟨interior,rfl⟩,?_⟩⟩
    simpa only [PrimeFactors.SparseProductPositions.word,restore,bits] using twoPowSum_toFinset_bitIndices p
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro j _
  exact card_image_le.trans_eq (by rw [card_powersetCard,Nat.card_Icc])

attribute [local irreducible] hits orderedHits smallPrimes primes eligible ordered sample

private theorem orient {p q a b : ℕ} (pIn : p∈primes) (qIn : q∈primes) (h : Promise a b p q) :
    (p,q)∈smallPrimes a ×ˢ smallPrimes b ∨ (q,p)∈smallPrimes a ×ˢ smallPrimes b := by
  simp only [smallPrimes,mem_product,mem_filter]
  exact h.imp (fun z => ⟨⟨pIn,z.1⟩,qIn,z.2⟩) (fun z => ⟨⟨qIn,z.1⟩,pIn,z.2⟩)

/-- In the canonical smaller-first sample, sorting the two weight-limited
slots gives every pair, including cases where either prime fits both slots. -/
theorem capacity (a b : ℕ) : (hits a b).card≤slots a*slots b := by
  let sort (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)
  have sub : hits a b ⊆ (smallPrimes a ×ˢ smallPrimes b).image sort := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter,eligible,sample,mem_filter] at h
    obtain ⟨⟨member,lt⟩,weights⟩ := h
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp member
    rcases orient P Q weights with h|h
    · exact mem_image.mpr ⟨(p,q),h,by simp [sort,min_eq_left lt.le,max_eq_right lt.le]⟩
    · exact mem_image.mpr ⟨(q,p),h,by simp [sort,min_eq_right lt.le,max_eq_left lt.le]⟩
  exact (card_le_card sub).trans (card_image_le.trans ((card_product ..).le.trans
    (Nat.mul_le_mul single single)))

/-- The uniformly ordered sample has at most twice as many promised pairs. -/
theorem ordered_capacity (a b : ℕ) : (orderedHits a b).card≤2*(slots a*slots b) := by
  let S := smallPrimes a ×ˢ smallPrimes b
  have sub : orderedHits a b ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [orderedHits,mem_filter] at h
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp h.1
    rcases orient P Q h.2 with z|z
    · exact mem_union_left _ z
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),z,rfl⟩)
  have size : S.card ≤ slots a*slots b := (card_product ..).le.trans (Nat.mul_le_mul single single)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add size (card_image_le.trans size)).trans_eq (two_mul _).symm))

theorem slot_counts : slots 4=522754 ∧ slots 5=177911294 ∧ slots 8=1568752636529156 := by
  simp only [slots,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

private theorem count_fraction {a b e : ℕ} (small : 21000000*(2^e*(slots a*slots b))≤2^2046) :
    2^e*(hits a b).card<eligible.card ∧
    2^e*(orderedHits a b).card<(ordered fun _ => True).card := by
  have bound : 2^e*(slots a*slots b)<eligible.card := Nat.lt_of_mul_lt_mul_left
    (small.trans_lt ChebyshevPrimeSample.eligible_count)
  refine ⟨(Nat.mul_le_mul_left _ (capacity a b)).trans_lt bound,?_⟩
  rw [two_orders,←eligible]
  calc
    2^e*(orderedHits a b).card ≤ 2^e*(2*(slots a*slots b)) := Nat.mul_le_mul_left _ (ordered_capacity a b)
    _ = 2*(2^e*(slots a*slots b)) := by ring
    _ < 2*eligible.card := Nat.mul_lt_mul_of_pos_left bound (by decide)

theorem four_five : 2^1975*(hits 4 5).card<eligible.card ∧
    2^1975*(orderedHits 4 5).card<(ordered fun _ => True).card := by
  apply count_fraction
  rw [slot_counts.1,slot_counts.2.1]
  decide +kernel

theorem four_eight : 2^1952*(hits 4 8).card<eligible.card ∧
    2^1952*(orderedHits 4 8).card<(ordered fun _ => True).card := by
  apply count_fraction
  rw [slot_counts.1,slot_counts.2.2]
  decide +kernel

/-- At least one prime is sparse; the other prime can have any binary weight. -/
noncomputable def oneSparse (w : ℕ) (s : Finset (ℕ×ℕ)) :=
  s.filter fun z => (bits z.1).card≤w ∨ (bits z.2).card≤w

private theorem all_slots : slots 1024=2^1022 := Nat.sum_range_choose 1022

private theorem one_eq (w : ℕ) (s : Finset (ℕ×ℕ)) (sub : s⊆ordered fun _ => True) :
    oneSparse w s=s.filter (fun z => Promise w 1024 z.1 z.2) := by
  have size {p : ℕ} (h : p∈primes) : (bits p).card≤1024 := by
    rw [primes,mem_filter,mem_Ico] at h
    have top : p<2^(1023+1) := h.1.2.trans_eq (by decide +kernel)
    exact (card_le_card (PrimeFactors.SparseProductPositions.within_width top)).trans_eq (card_range _)
  ext z
  simp only [oneSparse,mem_filter]
  apply and_congr_right
  intro h
  obtain ⟨P,Q,_,_,_⟩ := mem_ordered.mp (sub h)
  simp only [Promise,size P,size Q,and_true]

/-- Every direct test of a proposed divisor with at most four set bits
requires this event to return a proper divisor of the semiprime. -/
theorem four_unrestricted :
    2^980*(oneSparse 4 eligible).card<eligible.card ∧
    2^980*(oneSparse 4 (ordered fun _ => True)).card<(ordered fun _ => True).card := by
  have sorted : eligible ⊆ ordered (fun _ => True) := by
    rw [eligible,sample]
    exact filter_subset ..
  rw [one_eq 4 _ sorted,one_eq 4 _ Subset.rfl,←hits,←orderedHits]
  apply count_fraction (a:=4) (b:=1024)
  rw [slot_counts.1,all_slots]
  decide +kernel

/-- Every candidate produced from the public product obeys the menu's
weight limit, whatever carry budget was supplied. -/
theorem menu_weight {N D W x : ℕ} (mem : x∈PublicSparseCarryMenu.menu N D W) :
    (bits x).card≤W := by
  obtain ⟨w,hw,candidate⟩ := mem_biUnion.mp mem
  obtain ⟨s,hs,rfl⟩ := mem_image.mp candidate
  obtain ⟨_,card⟩ := mem_powersetCard.mp hs
  obtain ⟨two,bound⟩ := mem_Icc.mp hw
  rw [bits,PrimeFactors.SparseProductPositions.word,toFinset_bitIndices_twoPowSum]
  exact (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) 1).trans
    (by omega))

/-- Actual direct divisibility hits. The displacement budget can depend on
the product, and membership even allows trying every displacement budget. -/
noncomputable def directHits (w : ℕ) (s : Finset (ℕ×ℕ)) := s.filter fun z =>
  ∃ D x : ℕ, x∈PublicSparseCarryMenu.menu (z.1*z.2) D w ∧ 1<x ∧ x<z.1*z.2 ∧ x∣z.1*z.2

theorem direct_subset (w : ℕ) (s : Finset (ℕ×ℕ)) (sub : s⊆ordered fun _ => True) :
    directHits w s ⊆ oneSparse w s := by
  rintro ⟨p,q⟩ hit
  rw [directHits,mem_filter] at hit
  obtain ⟨pair,D,x,mem,large,small,dvd⟩ := hit
  obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp (sub pair)
  rw [primes,mem_filter] at P Q
  have cases := (PrimeFactors.mem_semiprime_divisors P.2 Q.2).mp
    (Nat.mem_divisors.mpr ⟨dvd,(Nat.mul_pos P.2.pos Q.2.pos).ne'⟩)
  have weight := menu_weight mem
  rw [oneSparse,mem_filter]
  refine ⟨pair,?_⟩
  rcases cases with eq|eq|eq|eq
  · omega
  · exact Or.inl (eq ▸ weight)
  · exact Or.inr (eq ▸ weight)
  · omega

theorem direct_four : 2^980*(directHits 4 eligible).card<eligible.card ∧
    2^980*(directHits 4 (ordered fun _ => True)).card<(ordered fun _ => True).card := by
  have sorted : eligible ⊆ ordered (fun _ => True) := by
    rw [eligible,sample]
    exact filter_subset ..
  exact ⟨(Nat.mul_le_mul_left _ (card_le_card (direct_subset 4 _ sorted))).trans_lt four_unrestricted.1,
    (Nat.mul_le_mul_left _ (card_le_card (direct_subset 4 _ Subset.rfl))).trans_lt four_unrestricted.2⟩

end PrimeFactors.SparseFactorWeightPopulation
