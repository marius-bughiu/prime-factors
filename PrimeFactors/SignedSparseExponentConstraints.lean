import PrimeFactors.SignedPowerClusters
import PrimeFactors.SignedSparseRigidity

/-! # Relative exponent constraints for a signed sparse product

Product occurrences and target occurrences are tagged separately. A true
integer product gives balanced, narrow blocks. Within-block differences and
one anchored factor exponent uniquely specify the row and column exponents. -/
namespace PrimeFactors.SignedSparseExponentConstraints
open Finset SignedSparseRigidity SignedPowerClusters

variable {ι κ γ : Type*}

abbrev Atom (ι κ γ : Type*) := (ι × κ) ⊕ γ

def terms (P : Digits ι) (Q : Digits κ) (R : Digits γ) : Finset (Atom ι κ γ) :=
  (P.support ×ˢ Q.support).disjSum R.support

def height (P : Digits ι) (Q : Digits κ) (R : Digits γ) : Atom ι κ γ → ℕ :=
  Sum.elim (fun z => P.exponent z.1+Q.exponent z.2) R.exponent

def weight (P : Digits ι) (Q : Digits κ) (R : Digits γ) : Atom ι κ γ → ℤ :=
  Sum.elim (fun z => P.term z.1*Q.term z.2) (fun g => -R.term g)

def proposed (x : ι → ℤ) (y : κ → ℤ) (R : Digits γ) : Atom ι κ γ → ℤ :=
  Sum.elim (fun z => x z.1+y z.2) (fun g => R.exponent g)

theorem term_count (P : Digits ι) (Q : Digits κ) (R : Digits γ) :
    (terms P Q R).card=P.support.card*Q.support.card+R.support.card := by
  simp [terms]

private theorem abs_digit {α : Type*} (P : Digits α) {i : α} (hi : i∈P.support) :
    |P.term i|=(2:ℤ)^P.exponent i := by
  rcases P.signed i hi with h|h <;> simp [Digits.term,h]

theorem signed (P : Digits ι) (Q : Digits κ) (R : Digits γ)
    (u : Atom ι κ γ) (hu : u∈terms P Q R) : |weight P Q R u|=(2:ℤ)^height P Q R u := by
  cases u with
  | inl z =>
    obtain ⟨hp,hq⟩ := mem_product.mp (inl_mem_disjSum.mp hu)
    simp [weight,height,abs_mul,abs_digit P hp,abs_digit Q hq,pow_add]
  | inr g => simpa [weight,height] using abs_digit R (inr_mem_disjSum.mp hu)

theorem zero_sum (P : Digits ι) (Q : Digits κ) (R : Digits γ)
    (product : (∑ i∈P.support, P.term i)*(∑ j∈Q.support, Q.term j)=∑ g∈R.support, R.term g) :
    ∑ u∈terms P Q R, weight P Q R u=0 := by
  rw [terms,weight,sum_sumElim,sum_product' _ _ (fun i j => P.term i*Q.term j),←sum_mul_sum,product]
  simp

/-- All occurrences are used exactly once, and no proper nonempty subfamily
of any block already balances. -/
structure Blocks [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
    (P : Digits ι) (Q : Digits κ) (R : Digits γ) (B : Finset (Finset (Atom ι κ γ))) : Prop where
  cover : B.biUnion id=terms P Q R
  disjoint : B.toSet.PairwiseDisjoint id
  minimal : ∀ b∈B, MinimalZero (weight P Q R) b

theorem exists_blocks [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
    (P : Digits ι) (Q : Digits κ) (R : Digits γ)
    (product : (∑ i∈P.support, P.term i)*(∑ j∈Q.support, Q.term j)=∑ g∈R.support, R.term g) :
    ∃ B, Blocks P Q R B := by
  obtain ⟨B,hc,hd,hm⟩ := minimal_partition _ _ (zero_sum P Q R product)
  exact ⟨B,hc,hd,hm⟩

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
variable {P : Digits ι} {Q : Digits κ} {R : Digits γ} {B : Finset (Finset (Atom ι κ γ))}

theorem Blocks.span (partition : Blocks P Q R B) {b} (hb : b∈B) {x y : Atom ι κ γ}
    (hx : x∈b) (hy : y∈b) : height P Q R y-height P Q R x≤b.card-2 := by
  exact sharp_diameter _ _ (fun i hi=>signed P Q R i (partition.cover ▸ mem_biUnion.mpr ⟨b,hb,hi⟩))
    (partition.minimal b hb) hx hy

theorem Blocks.global_span (partition : Blocks P Q R B) {b} (hb : b∈B) {x y : Atom ι κ γ}
    (hx : x∈b) (hy : y∈b) :
    height P Q R y-height P Q R x≤P.support.card*Q.support.card+R.support.card-2 := by
  have sub : b⊆terms P Q R := fun i hi=>partition.cover ▸ mem_biUnion.mpr ⟨b,hb,hi⟩
  have count := card_le_card sub
  rw [term_count] at count
  exact (partition.span hb hx hy).trans (Nat.sub_le_sub_right count 2)

/-- The given data consist only of relative offsets in each proposed block. -/
def Preserves (P : Digits ι) (Q : Digits κ) (R : Digits γ)
    (B : Finset (Finset (Atom ι κ γ))) (x : ι → ℤ) (y : κ → ℤ) : Prop :=
  ∀ b∈B, ∀ u∈b, ∀ v∈b,
    proposed x y R u-proposed x y R v=(height P Q R u:ℤ)-height P Q R v

private noncomputable def label (B : Finset (Finset (Atom ι κ γ))) (u : Atom ι κ γ) : Finset (Atom ι κ γ) := by
  classical
  exact if hit : ∃ b∈B, u∈b then hit.choose else ∅

private theorem label_spec (partition : Blocks P Q R B) {u} (hu : u∈terms P Q R) :
    label B u∈B ∧ u∈label B u := by
  have hit : ∃ b∈B, u∈b := mem_biUnion.mp (partition.cover ▸ hu)
  simpa only [label,dif_pos hit] using hit.choose_spec

private theorem label_of_mem (partition : Blocks P Q R B) {b u} (hb : b∈B) (hu : u∈b) :
    label B u=b := by
  have ⟨inB,inside⟩ := label_spec partition (partition.cover ▸ mem_biUnion.mpr ⟨b,hb,hu⟩)
  by_contra ne
  exact disjoint_left.mp (partition.disjoint inB hb ne) inside hu

private theorem balance (partition : Blocks P Q R B) (b : Finset (Atom ι κ γ)) :
    blockSum P Q (fun z=>label B (.inl z)) b =
      ∑ g ∈ R.support.filter (fun g=>label B (.inr g)=b), R.term g := by
  classical
  let left := (P.support ×ˢ Q.support).filter fun z => label B (.inl z)=b
  let right := R.support.filter fun g => label B (.inr g)=b
  have key : ∑ u∈left.disjSum right, weight P Q R u=0 := by
    by_cases hb : b∈B
    · have eq : left.disjSum right=b := by
        ext u
        cases u with
        | inl z =>
          rw [inl_mem_disjSum]
          constructor
          · intro mem
            obtain ⟨hz,he⟩ := mem_filter.mp mem
            exact he ▸ (label_spec partition (inl_mem_disjSum.mpr hz)).2
          · intro hz
            have member : Sum.inl z∈terms P Q R := partition.cover ▸ mem_biUnion.mpr ⟨b,hb,hz⟩
            exact mem_filter.mpr ⟨inl_mem_disjSum.mp member,label_of_mem partition hb hz⟩
        | inr g =>
          rw [inr_mem_disjSum]
          constructor
          · intro mem
            obtain ⟨hg,he⟩ := mem_filter.mp mem
            exact he ▸ (label_spec partition (inr_mem_disjSum.mpr hg)).2
          · intro hg
            have member : Sum.inr g∈terms P Q R := partition.cover ▸ mem_biUnion.mpr ⟨b,hb,hg⟩
            exact mem_filter.mpr ⟨inr_mem_disjSum.mp member,label_of_mem partition hb hg⟩
      rw [eq]
      exact (partition.minimal b hb).2.1
    · have empty : left.disjSum right=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro u member
        apply hb
        cases u with
        | inl z =>
          obtain ⟨hz,he⟩ := mem_filter.mp (inl_mem_disjSum.mp member)
          exact he ▸ (label_spec partition (inl_mem_disjSum.mpr hz)).1
        | inr g =>
          obtain ⟨hg,he⟩ := mem_filter.mp (inr_mem_disjSum.mp member)
          exact he ▸ (label_spec partition (inr_mem_disjSum.mpr hg)).1
      simp [empty]
  rw [weight,sum_sumElim,sum_neg_distrib] at key
  change (∑ z∈left, P.term z.1*Q.term z.2)=∑ g∈right, R.term g
  omega

/-- Product speeds add, and the known target exponents have speed zero. -/
def velocity (u : ι → ℤ) (v : κ → ℤ) : Atom ι κ γ → ℤ :=
  Sum.elim (fun z=>u z.1+v z.2) (fun _=>0)

/-- The homogeneous system for this actual partition has trivial integral
kernel when any one factor exponent is fixed. -/
theorem Blocks.kernel (partition : Blocks P Q R B)
    (u : ι → ℤ) (v : κ → ℤ) {i₀ : ι} (anchor : i₀∈P.support)
    (cols : Q.support.Nonempty) (fixed : u i₀=0)
    (same : ∀ b∈B, ∀ h∈b, ∀ k∈b, velocity u v h=velocity u v k) :
    (∀ i∈P.support, u i=0) ∧ (∀ j∈Q.support, v j=0) := by
  apply partition_rigid P Q u v anchor cols fixed
    (fun z=>label B (.inl z)) R.support (fun g=>label B (.inr g)) R.term
  · intro z hz w hw eq
    obtain ⟨inB,member⟩ := label_spec partition (u:=Sum.inl z) (inl_mem_disjSum.mpr hz)
    have other := (label_spec partition (u:=Sum.inl w) (inl_mem_disjSum.mpr hw)).2
    exact same _ inB _ member _ (eq ▸ other)
  · intro z hz g hg eq
    obtain ⟨inB,member⟩ := label_spec partition (u:=Sum.inl z) (inl_mem_disjSum.mpr hz)
    have other := (label_spec partition (u:=Sum.inr g) (inr_mem_disjSum.mpr hg)).2
    exact same _ inB _ member _ (eq ▸ other)
  · exact balance partition

/-- A second assignment need only obey the same offsets and anchor, without
itself being assumed to multiply to the target or have distinct exponents. -/
theorem Blocks.unique_assignment (partition : Blocks P Q R B)
    (x : ι → ℤ) (y : κ → ℤ) {i₀ : ι} (anchor : i₀∈P.support)
    (cols : Q.support.Nonempty) (fixed : x i₀=P.exponent i₀)
    (solution : Preserves P Q R B x y) :
    (∀ i∈P.support, x i=P.exponent i) ∧ (∀ j∈Q.support, y j=Q.exponent j) := by
  let u := fun i=>x i-P.exponent i
  let v := fun j=>y j-Q.exponent j
  have shift (a : Atom ι κ γ) : velocity u v a=proposed x y R a-(height P Q R a:ℤ) := by
    cases a with
    | inl z => simp [velocity,proposed,height,u,v]; ring
    | inr g => simp [velocity,proposed,height]
  have same b (hb : b∈B) h (hh : h∈b) k (hk : k∈b) : velocity u v h=velocity u v k := by
    rw [shift,shift]
    have := solution b hb h hh k hk
    omega
  obtain ⟨rows,cols⟩ := partition.kernel u v anchor cols (by simp [u,fixed]) same
  exact ⟨fun i hi=>sub_eq_zero.mp (rows i hi),fun j hj=>sub_eq_zero.mp (cols j hj)⟩

/-- Integer offsets are bounded by the local term count, independently of bit width. -/
theorem Blocks.offset_bound (partition : Blocks P Q R B) {b} (hb : b∈B) {x y : Atom ι κ γ}
    (hx : x∈b) (hy : y∈b) :
    |(height P Q R y:ℤ)-height P Q R x|≤((b.card-2:ℕ):ℤ) := by
  have up := partition.span hb hx hy
  have down := partition.span hb hy hx
  exact abs_le.mpr ⟨by omega,by omega⟩

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq γ] in
/-- Offsets from one reference in each block suffice for all pairwise differences. -/
theorem preserves_iff_root (base : ↥B → Atom ι κ γ) (inside : ∀ b : ↥B, base b∈b.val)
    (x : ι → ℤ) (y : κ → ℤ) : Preserves P Q R B x y ↔
      ∀ b : ↥B, ∀ u∈b.val, proposed x y R u-proposed x y R (base b)=
        (height P Q R u:ℤ)-height P Q R (base b) := by
  constructor
  · intro all b u hu
    exact all b.val b.property u hu (base b) (inside b)
  · intro offsets b hb a ha u hu
    have first := offsets ⟨b,hb⟩ a ha
    have second := offsets ⟨b,hb⟩ u hu
    omega

/-- Each reference has offset zero, leaving exactly L minus the block count
nontrivial offset slots when the product/target family has L occurrences. -/
theorem Blocks.offset_slots (partition : Blocks P Q R B) :
    (∑ b∈B, (b.card-1))+B.card=P.support.card*Q.support.card+R.support.card := by
  calc
    _ = ∑ b∈B, ((b.card-1)+1) := by simp [sum_add_distrib]
    _ = ∑ b∈B, b.card := sum_congr rfl fun b hb => by
      have := card_pos.mpr (partition.minimal b hb).1
      omega
    _ = (B.biUnion id).card := (card_biUnion partition.disjoint).symm
    _ = _ := by rw [partition.cover,term_count]

/-- The factor product provides blocks and width-independent offsets. These
offsets uniquely reconstruct every actual factor exponent at a fixed anchor. -/
theorem reconstruction (P : Digits ι) (Q : Digits κ) (R : Digits γ)
    {i₀ : ι} (anchor : i₀∈P.support) (cols : Q.support.Nonempty)
    (product : (∑ i∈P.support, P.term i)*(∑ j∈Q.support, Q.term j)=∑ g∈R.support, R.term g) :
    ∃ B, Blocks P Q R B ∧
      (∀ b∈B, ∀ h∈b, ∀ k∈b, |(height P Q R h:ℤ)-height P Q R k|≤((b.card-2:ℕ):ℤ)) ∧
      ∀ (x : ι → ℤ) (y : κ → ℤ), x i₀=P.exponent i₀ → Preserves P Q R B x y →
        (∀ i∈P.support, x i=P.exponent i) ∧ (∀ j∈Q.support, y j=Q.exponent j) := by
  obtain ⟨B,hB⟩ := exists_blocks P Q R product
  exact ⟨B,hB,fun _ hb _ hh _ hk=>hB.offset_bound hb hk hh,
    fun x y fixed solution=>hB.unique_assignment x y anchor cols fixed solution⟩

end PrimeFactors.SignedSparseExponentConstraints
