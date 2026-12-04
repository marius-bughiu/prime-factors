import PrimeFactors.CyclicComplementCarryPositions

/-! # Counting room for a cyclic complement partner

Every selected bit restricts the possible partner bits by one cyclic
translation. Their intersection contains every genuine partner position.
Two selected positions also force a repeated difference in the public
support, after expanding it by the allowed carry distance. -/

namespace PrimeFactors.CyclicComplementPartners

open Finset BinaryCarryLocalization CyclicComplementCarryPositions
open scoped Classical

/-- Public support expanded backwards by the allowed number of cyclic carries. -/
noncomputable def neighborhood (N h T : ℕ) : Finset ℕ :=
  (range h).filter (Compatible N h T)

/-- The low-prefix prior, truncated at the supplied exclusive coordinate bound. -/
noncomputable def prior (N h L cutoff : ℕ) : Finset ℕ :=
  TruncatedBinaryCarryPositions.allowed N h L ∩ Ico 1 cutoff

noncomputable def partners (h : ℕ) (selected possible support : Finset ℕ) : Finset ℕ :=
  possible.filter fun j => ∀ i∈selected, (i+j)%h ∈ support

/-- Positions contributing one ordered difference of a prescribed length. -/
noncomputable def overlap (h gap : ℕ) (support : Finset ℕ) : Finset ℕ :=
  support.filter fun i => (i+gap)%h∈support

/-- One more selected bit intersects the current possibilities with one shifted row. -/
theorem insert_partner (h i : ℕ) (selected possible support : Finset ℕ) :
    partners h (insert i selected) possible support =
      (partners h selected possible support).filter (fun j => (i+j)%h∈support) := by
  ext j
  simp [partners,and_assoc,and_left_comm,and_comm]

/-- Any prior and support supersets can be used, and the empty partner is allowed. -/
theorem partner_cover {h : ℕ} {A B selected possible support : Finset ℕ}
    (known : selected⊆A) (initial : B⊆possible) (cover : ∀ i∈A, ∀ j∈B, (i+j)%h∈support) :
    B⊆partners h selected possible support := by
  intro j hj
  exact mem_filter.mpr ⟨initial hj,fun i hi => cover i (known hi) j hj⟩

/-- With no missing terms the expanded support is exactly the visible bits. -/
theorem zero_slack {N h T : ℕ} (width : 0<h) (full : T=(bits (N%(2^h-1))).card) :
    neighborhood N h T=bits (N%(2^h-1)) := by
  have one : 1<(2:ℕ)^h := one_lt_pow₀ (by decide) width.ne'
  have small : N%(2^h-1)<2^h := (Nat.mod_lt _ (by omega)).trans (by omega)
  have bounded : ∀ i∈bits (N%(2^h-1)), i<h := by
    intro i hi
    have pow := Nat.two_pow_le_of_mem_bitIndices (by simpa only [bits,List.mem_toFinset] using hi)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (pow.trans_lt small)
  ext i
  simp only [neighborhood,mem_filter,mem_range,Compatible,full,Nat.sub_self,Nat.le_zero,
    exists_eq_left',Nat.add_zero]
  constructor
  · rintro ⟨lt,_,rfl,hit⟩
    simpa only [add_zero,Nat.mod_eq_of_lt lt] using hit
  · exact fun hit => ⟨bounded _ hit,0,rfl,by simpa only [add_zero,Nat.mod_eq_of_lt (bounded _ hit)]⟩

private theorem pair_support {N h T u v : ℕ} (agree : N ≡ u*v [MOD 2^h-1])
    (budget : (bits u).card*(bits v).card≤T) (small : T<h) :
    ∀ i∈bits u, ∀ j∈bits v, (i+j)%h∈neighborhood N h T := by
  intro i hi j hj
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
    (compatible_mod ..).mpr ((pairs agree budget small).2 i hi j hj)⟩

/-- Each distinct possible partner contributes a different starting position
for this gap. The conclusion counts cyclic occurrences, including overlaps. -/
theorem repeated_difference {h i k : ℕ} {B support : Finset ℕ} (ordered : i≤k)
    (bounded : ∀ j∈B, j<h) (left : ∀ j∈B, (i+j)%h∈support)
    (right : ∀ j∈B, (k+j)%h∈support) :
    B.card ≤ (overlap h (k-i) support).card := by
  let shift (j : ℕ) := (i+j)%h
  have injective : Set.InjOn shift B := by
    intro x hx y hy same
    exact (Nat.ModEq.add_left_cancel' i same).eq_of_lt_of_lt (bounded _ hx) (bounded _ hy)
  rw [←card_image_iff.mpr injective]
  apply card_le_card
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  apply mem_filter.mpr
  refine ⟨left j hj,?_⟩
  dsimp only [shift]
  rw [Nat.mod_add_mod,show i+j+(k-i)=k+j by omega]
  exact right _ hj

/-- The gap between any two occupied bits recurs at least once per partner bit. -/
theorem cyclic_difference {N h T u v i k : ℕ} (agree : N ≡ u*v [MOD 2^h-1])
    (budget : (bits u).card*(bits v).card≤T) (small : T<h) (width : v<2^h)
    (ordered : i≤k) (left : i∈bits u) (right : k∈bits u) :
    (bits v).card≤(overlap h (k-i) (neighborhood N h T)).card := by
  have cover := pair_support agree budget small
  apply repeated_difference ordered _ (cover i left) (cover k right)
  intro j hj
  have pow := Nat.two_pow_le_of_mem_bitIndices (by simpa only [bits,List.mem_toFinset] using hj)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (pow.trans_lt width)

/-- The live intersection caps both partial-product populations. The bound
with an added one restores the zeroth bit of the original odd complement. -/
theorem prefix_room {h L T cutoff x y : ℕ} {selected : Finset ℕ} (ox : Odd x) (oy : Odd y)
    (cut : cutoff≤h) (xw : x<2^cutoff) (yw : y<2^cutoff)
    (lowBudget : (bits x).card*(bits y).card≤L)
    (cycBudget : ((bits x).card-1)*((bits y).card-1)≤T) (small : T<h)
    (known : selected⊆(bits x).erase 0) :
    let N := (2^h-x)*(2^h-y)
    let possible := prior N h L cutoff
    let room := (partners h selected possible (neighborhood N h T)).card
    selected⊆possible ∧ (bits y).card-1≤room ∧
      (bits (N%(2^h-1))).card≤((bits x).card-1)*room ∧ (bits (N%2^h)).card≤(bits x).card*(room+1) := by
  let N := (2^h-x)*(2^h-y)
  let possible := prior N h L cutoff
  let room := (partners h selected possible (neighborhood N h T)).card
  have pw := Nat.pow_le_pow_right (by decide : 0<2) cut
  have xh := xw.trans_le pw
  have yh := yw.trans_le pw
  have low := TruncatedBinaryCarryPositions.complement_coverage ox oy xh yh lowBudget
  have inside {i z : ℕ} (width : z<2^cutoff) (hit : i∈(bits z).erase 0)
      (covered : i∈TruncatedBinaryCarryPositions.allowed N h L) : i∈possible := by
    obtain ⟨nz,hb⟩ := mem_erase.mp hit
    have pow := Nat.two_pow_le_of_mem_bitIndices (by simpa only [bits,List.mem_toFinset] using hb)
    have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (pow.trans_lt width)
    exact mem_inter.mpr ⟨covered,mem_Ico.mpr ⟨by omega,lt⟩⟩
  have xp : (bits x).erase 0⊆possible := fun _ h => inside xw h (low (mem_union_left _ (mem_of_mem_erase h)))
  have yp : (bits y).erase 0⊆possible := fun _ h => inside yw h (low (mem_union_right _ (mem_of_mem_erase h)))
  obtain ⟨ex,nx,cx⟩ := strip_odd ox
  obtain ⟨ey,ny,cy⟩ := strip_odd oy
  have bx : (bits x).card-1=(bits (x-1)).card := by omega
  have by' : (bits y).card-1=(bits (y-1)).card := by omega
  have agree : N ≡ (x-1)*(y-1) [MOD 2^h-1] := by
    have xx : 2^h-1-(x-1)=2^h-x := by have := ox.pos; omega
    have yy : 2^h-1-(y-1)=2^h-y := by have := oy.pos; omega
    simpa only [N,xx,yy] using TruncatedBinaryCarryPositions.complement_modEq
      (Nat.sub_le_sub_right xh.le 1) (Nat.sub_le_sub_right yh.le 1)
  have budget := cycBudget
  rw [bx,by'] at budget
  have stripped (i) (hi : i∈(bits x).erase 0) : i∈bits (x-1) := by
    simpa only [ex,erase_insert nx] using hi
  have kept : bits (y-1)⊆possible := by simpa only [ey,erase_insert ny] using yp
  have count : (bits (y-1)).card≤room := card_le_card
    (partner_cover (fun i hi => stripped i (known hi)) kept (pair_support agree budget small))
  have obs := (pairs agree (le_refl _) (budget.trans_lt small)).1
  have lowObs := (TruncatedBinaryCarryPositions.pairs
    (TruncatedBinaryCarryPositions.complement_modEq xh.le yh.le) (le_refl _)).1
  exact ⟨known.trans xp,by simpa only [by'] using count,by simpa only [bx] using obs.trans (Nat.mul_le_mul_left _ count),
    lowObs.trans (Nat.mul_le_mul_left _ (by omega : (bits y).card≤room+1))⟩

end PrimeFactors.CyclicComplementPartners
