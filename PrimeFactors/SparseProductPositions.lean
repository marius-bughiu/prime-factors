import PrimeFactors.BinaryCarryLocalization

/-! # Public bit positions for odd factors with bounded binary weight

Each schoolbook partial product contributes one power of two. When the
other factor is odd, its zero bit includes every bit of the first factor
among those terms. Carry localization bounds their downward distance
from occupied positions of the product.
-/
namespace PrimeFactors.SparseProductPositions

open Finset BinaryCarryLocalization

/-- Coincident partial products remain separate terms. -/
noncomputable def terms (p q : ℕ) : Multiset ℕ :=
  ((bits p ×ˢ bits q).val).map (fun ij => ij.1+ij.2)

theorem terms_card (p q : ℕ) : (terms p q).card=(bits p).card*(bits q).card := by
  simp [terms]

theorem terms_value (p q : ℕ) : value (terms p q)=p*q := by
  unfold value terms
  rw [Multiset.map_map]
  change ∑ ij ∈ bits p ×ˢ bits q, (2:ℕ)^(ij.1+ij.2) = p*q
  rw [sum_product]
  simp only [pow_add,←mul_sum,←sum_mul,bits,twoPowSum_toFinset_bitIndices]

noncomputable def positions (N T : ℕ) : Finset ℕ :=
  (bits N).biUnion fun b => Icc (b-(T-(bits N).card)) b

theorem mem_positions {N T a : ℕ} : a∈positions N T ↔
    ∃ b∈bits N, a≤b ∧ b≤a+(T-(bits N).card) := by
  simp only [positions,mem_biUnion,mem_Icc]
  constructor <;> rintro ⟨b,hb,h₁,h₂⟩ <;> exact ⟨b,hb,by omega,by omega⟩

/-- An upper bound counts overlapping intervals separately. -/
theorem positions_card (N T : ℕ) :
    (positions N T).card≤(bits N).card*(T-(bits N).card+1) := by
  apply card_biUnion_le_card_mul
  intro b _
  rw [Nat.card_Icc]
  omega

/-- This covers every partial product, even when the factors are even. -/
theorem partial_products {p q T : ℕ} (budget : (bits p).card*(bits q).card≤T) :
    (bits (p*q)).card≤T ∧
    ∀ i∈bits p, ∀ j∈bits q, i+j∈positions (p*q) T := by
  obtain ⟨size,loc⟩ := locate (terms p q)
  rw [terms_value,terms_card] at size loc
  refine ⟨size.trans budget,?_⟩
  intro i hi j hj
  have term : i+j∈terms p q := Multiset.mem_map.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  obtain ⟨b,hb,le,count⟩ := loc _ term
  exact mem_positions.mpr ⟨b,hb,le,by omega⟩

private theorem zero_mem {p : ℕ} (odd : Odd p) : 0∈bits p := by
  obtain ⟨t,ht⟩ := odd
  rw [show p=2*t+1 by omega]
  simp [bits]

theorem coverage {p q T : ℕ} (op : Odd p) (oq : Odd q)
    (budget : (bits p).card*(bits q).card≤T) :
    bits p⊆positions (p*q) T ∧ bits q⊆positions (p*q) T := by
  have includePair := (partial_products budget).2
  exact ⟨fun _ hi => by simpa only [add_zero] using includePair _ hi 0 (zero_mem oq),
    fun _ hj => by simpa only [zero_add] using includePair 0 (zero_mem op) _ hj⟩

/-- Each known occupied partner bit supplies another necessary shift test.
In particular its top bit may be used when the partner's width is known. -/
theorem known_partner_bits {p q T : ℕ} (oq : Odd q)
    (budget : (bits p).card*(bits q).card≤T) {known : Finset ℕ} (valid : known⊆bits q) :
    bits p ⊆ (positions (p*q) T).filter (fun i => ∀ j∈known, i+j∈positions (p*q) T) := by
  intro i hi
  have term := (partial_products budget).2 i hi
  exact mem_filter.mpr ⟨by simpa only [add_zero] using term 0 (zero_mem oq),
    fun _ hj => term _ (valid hj)⟩

private theorem within_width {p h : ℕ} (cap : p<2^(h+1)) : bits p⊆range (h+1) := by
  intro i hi
  have le := Nat.two_pow_le_of_mem_bitIndices (by simpa only [bits,List.mem_toFinset] using hi)
  exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt cap))

private theorem sum_range (h : ℕ) : (∑ i∈range h, (2:ℕ)^i)+1=2^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,pow_succ]
    omega

private theorem top_mem {p h : ℕ} (lo : 2^h≤p) (hi : p<2^(h+1)) : h∈bits p := by
  by_contra miss
  have sub : bits p⊆range h := by
    intro i mem
    have := mem_range.mp (within_width hi mem)
    have ne : i≠h := fun eq => miss (eq ▸ mem)
    exact mem_range.mpr (by omega)
  have bound := sum_le_sum_of_subset_of_nonneg sub (f:=fun i => (2:ℕ)^i) (by intros; positivity)
  have eq : ∑ i∈bits p, (2:ℕ)^i=p := twoPowSum_toFinset_bitIndices p
  have total := sum_range h
  change (∑ i∈bits p,(2:ℕ)^i) ≤ ∑ i∈range h,(2:ℕ)^i at bound
  rw [eq] at bound
  omega

/-- The factor's known top and zero bits are removed before choosing its
remaining positions. Here h is the top bit index, so the bit width is h+1. -/
noncomputable def interior (N T h : ℕ) : Finset ℕ :=
  (positions N T ∩ range (h+1)) \ {0,h}

private noncomputable def word (h : ℕ) (s : Finset ℕ) := ∑ i∈insert 0 (insert h s), (2:ℕ)^i

noncomputable def candidates (N T h w : ℕ) : Finset ℕ :=
  ((interior N T h).powersetCard (w-2)).image (word h)

/-- Each chosen interior support gives a different integer. -/
theorem candidates_card (N T h w : ℕ) :
    (candidates N T h w).card = (interior N T h).card.choose (w-2) := by
  rw [candidates,card_image_iff.mpr _,card_powersetCard]
  intro s hs t ht same
  have subS := (mem_powersetCard.mp hs).1
  have subT := (mem_powersetCard.mp ht).1
  have eq : insert 0 (insert h s)=insert 0 (insert h t) := by
    simpa only [word,toFinset_bitIndices_twoPowSum] using congrArg (fun n : ℕ => n.bitIndices.toFinset) same
  ext i
  have forbid {z : Finset ℕ} (sub : z⊆interior N T h) (mem : i∈z) : i≠0 ∧ i≠h := by
    simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp (sub mem)).2
  constructor
  · intro mem
    have both : i∈insert 0 (insert h t) := eq ▸ mem_insert_of_mem (mem_insert_of_mem mem)
    simpa only [mem_insert,(forbid subS mem).1,(forbid subS mem).2,false_or] using both
  · intro mem
    have both : i∈insert 0 (insert h s) := eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem mem)
    simpa only [mem_insert,(forbid subT mem).1,(forbid subT mem).2,false_or] using both

/-- Every odd factor of the given width and weight occurs in the public family,
as soon as its partner's weight is covered by the partial-product budget. -/
theorem complete {p q T h w : ℕ} (op : Odd p) (oq : Odd q) (nonzero : 0<h)
    (lo : 2^h≤p) (hi : p<2^(h+1)) (weight : (bits p).card=w)
    (budget : (bits p).card*(bits q).card≤T) : p∈candidates (p*q) T h w := by
  let ends : Finset ℕ := {0,h}
  have e0 := zero_mem op
  have eh := top_mem lo hi
  have endsIn : ends⊆bits p := by
    intro i mem
    rcases (show i=0 ∨ i=h by simpa only [ends,mem_insert,mem_singleton] using mem) with rfl|rfl
    · exact e0
    · exact eh
  have sub := (coverage op oq budget).1
  let s := bits p \ ends
  have inside : s⊆interior (p*q) T h := by
    intro i mem
    obtain ⟨mem,ne⟩ := mem_sdiff.mp mem
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub mem,within_width hi mem⟩,ne⟩
  have card : s.card=w-2 := by
    rw [show s=bits p \ ends from rfl,card_sdiff endsIn,weight]
    simp [ends,ne_of_lt nonzero]
  have reconstruct : insert 0 (insert h s)=bits p := by
    ext i
    by_cases zero : i=0 <;> by_cases top : i=h <;> simp_all [s,ends]
  exact mem_image.mpr ⟨s,mem_powersetCard.mpr ⟨inside,card⟩,by
    simpa only [word,reconstruct,bits] using (twoPowSum_toFinset_bitIndices p)⟩

end PrimeFactors.SparseProductPositions
