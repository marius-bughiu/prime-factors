import PrimeFactors.TruncatedBinaryCarryPositions

/-! # Binary carries modulo a Mersenne number

A repeated term at the final position wraps to position zero. If the
initial count is strictly below the width, the resulting distinct
positions cannot fill the entire circle, so they encode the canonical
residue. Each carry reduces the count by one. -/

namespace PrimeFactors.CyclicComplementCarryPositions

open Finset BinaryCarryLocalization
open private PrimeFactors.SparseProductPositions.sum_range from PrimeFactors.SparseProductPositions

private theorem fold_pow (h a : ℕ) : 2^a ≡ 2^(a%h) [MOD 2^h-1] := by
  have one : 2^h ≡ 1 [MOD 2^h-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow h 2 (by decide))).mpr dvd_rfl).symm
  calc
    2^a = 2^(a%h)*(2^h)^(a/h) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(a%h)*1^(a/h) [MOD 2^h-1] := (Nat.ModEq.refl _).mul (one.pow _)
    _ = _ := by simp

private theorem carry (h e : ℕ) (s : Multiset ℕ) :
    value (e ::ₘ e ::ₘ s) ≡ value ((e+1)%h ::ₘ s) [MOD 2^h-1] := by
  have eq : value (e ::ₘ e ::ₘ s)=2^(e+1)+value s := by
    simp only [value,Multiset.map_cons,Multiset.sum_cons,pow_succ]
    omega
  rw [eq]
  simpa only [value,Multiset.map_cons,Multiset.sum_cons] using
    (fold_pow h (e+1)).add (Nat.ModEq.refl (value s))

/-- Every original position reaches a final bit after at most one unit of
cyclic distance for each term lost. All positions start in the range [0,h). -/
theorem locate {N h : ℕ} (s : Multiset ℕ) (bounded : ∀ a∈s, a<h) (mass : s.card<h)
    (agree : N ≡ value s [MOD 2^h-1]) :
    (bits (N%(2^h-1))).card ≤ s.card ∧
    ∀ a∈s, ∃ d, d+(bits (N%(2^h-1))).card ≤ s.card ∧ (a+d)%h ∈ bits (N%(2^h-1)) := by
  classical
  by_cases distinct : s.Nodup
  · let t : Finset ℕ := ⟨s,distinct⟩
    have binary := Nat.geomSum_lt (by decide : 2≤2) (s:=t) bounded
    have full := PrimeFactors.SparseProductPositions.sum_range h
    have small : value s<2^h-1 := by
      change (∑ i∈t, (2:ℕ)^i)<2^h-1
      by_contra! high
      have equal : (∑ i∈t, (2:ℕ)^i)=∑ i∈range h, (2:ℕ)^i := by omega
      have sets := geomSum_injective (by decide : 2≤2) equal
      have cards := congrArg Finset.card sets
      rw [card_range] at cards
      exact mass.ne cards
    have residue : N%(2^h-1)=value s :=
      (show N%(2^h-1)=value s%(2^h-1) from agree).trans (Nat.mod_eq_of_lt small)
    have eq : bits (value s)=t := by
      change (∑ i∈t, (2:ℕ)^i).bitIndices.toFinset=t
      exact toFinset_bitIndices_twoPowSum _
    rw [residue,eq]
    exact ⟨le_rfl,fun a ha => ⟨0,by simp [t],by simpa only [add_zero,Nat.mod_eq_of_lt (bounded _ ha)]⟩⟩
  · rw [Multiset.nodup_iff_ne_cons_cons] at distinct
    push_neg at distinct
    obtain ⟨e,rest,rfl⟩ := distinct
    have hp : 0<h := by omega
    have sub : ∀ a∈((e+1)%h ::ₘ rest), a<h := by
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl|kept
      · exact Nat.mod_lt _ hp
      · exact bounded _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem kept))
    have ⟨size,cover⟩ := locate ((e+1)%h ::ₘ rest) sub
      (by simp only [Multiset.card_cons] at mass ⊢; omega) (agree.trans (carry h e rest))
    simp only [Multiset.card_cons] at size cover ⊢
    refine ⟨by omega,?_⟩
    intro a ha
    by_cases same : a=e
    · subst a
      obtain ⟨d,limit,seen⟩ := cover ((e+1)%h) (Multiset.mem_cons_self ..)
      refine ⟨d+1,by omega,?_⟩
      rwa [Nat.mod_add_mod,show e+1+d=e+(d+1) by omega] at seen
    · have kept : a∈rest := by simpa [same] using ha
      obtain ⟨d,limit,seen⟩ := cover _ (Multiset.mem_cons_of_mem kept)
      exact ⟨d,by omega,seen⟩
termination_by s.card
decreasing_by subst s; simp

private theorem fold_value (h : ℕ) (s : Multiset ℕ) :
    value s ≡ value (s.map (·%h)) [MOD 2^h-1] := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simpa only [value,Multiset.map_cons,Multiset.sum_cons] using (fold_pow h a).add ih

def Compatible (N h T a : ℕ) : Prop :=
  ∃ d≤T-(bits (N%(2^h-1))).card, (a+d)%h ∈ bits (N%(2^h-1))

@[simp] theorem compatible_mod (N h T a : ℕ) :
    Compatible N h T (a%h) ↔ Compatible N h T a := by
  simp only [Compatible,Nat.mod_add_mod]

/-- The two unknown supports must satisfy this constraint for every pair
of bits. Only the public residue, width and weight budget enter the test. -/
theorem pairs {N h T u v : ℕ} (agree : N ≡ u*v [MOD 2^h-1])
    (budget : (bits u).card*(bits v).card≤T) (small : T<h) :
    (bits (N%(2^h-1))).card≤T ∧ ∀ i∈bits u, ∀ j∈bits v, Compatible N h T (i+j) := by
  let s := SparseProductPositions.terms u v
  have card : s.card≤T := by simpa only [s,SparseProductPositions.terms_card] using budget
  have folded := (show N ≡ value s [MOD 2^h-1] by simpa only [s,SparseProductPositions.terms_value] using agree).trans
    (fold_value h s)
  have hp : 0<h := by omega
  obtain ⟨size,whereAt⟩ := locate (s.map (·%h))
    (fun _ hab => by obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hab; exact Nat.mod_lt a hp)
    (by simpa only [Multiset.card_map] using card.trans_lt small) folded
  simp only [Multiset.card_map] at size whereAt
  refine ⟨size.trans card,?_⟩
  intro i hi j hj
  have term : i+j∈s := Multiset.mem_map.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  obtain ⟨d,limit,seen⟩ := whereAt ((i+j)%h) (Multiset.mem_map.mpr ⟨i+j,term,rfl⟩)
  exact ⟨d,by omega,by simpa only [Nat.mod_add_mod] using seen⟩

/-- Strictly sub-width positive products cannot reduce to an all-zero word. -/
theorem positive_residue {N h T u v : ℕ} (agree : N ≡ u*v [MOD 2^h-1])
    (up : 0<u) (vp : 0<v) (budget : (bits u).card*(bits v).card≤T) (small : T<h) :
    0<N%(2^h-1) := by
  have occupied {z : ℕ} (positive : 0<z) : (bits z).Nonempty := by
    by_contra empty
    have total : ∑ i∈bits z, (2:ℕ)^i=z := twoPowSum_toFinset_bitIndices z
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,sum_empty] at total
    omega
  obtain ⟨i,hi⟩ := occupied up
  obtain ⟨j,hj⟩ := occupied vp
  obtain ⟨d,_,seen⟩ := (pairs agree budget small).2 i hi j hj
  apply Nat.pos_of_ne_zero
  intro zero
  simp [zero,bits] at seen

theorem complement_pairs {h T u v : ℕ} (hu : u≤2^h-1) (hv : v≤2^h-1)
    (budget : (bits u).card*(bits v).card≤T) (small : T<h) :
    let N := (2^h-1-u)*(2^h-1-v)
    (bits (N%(2^h-1))).card≤T ∧ ∀ i∈bits u, ∀ j∈bits v, Compatible N h T (i+j) :=
  pairs (TruncatedBinaryCarryPositions.complement_modEq hu hv) budget small

/-- Subtracting one from an odd complement removes exactly its zeroth bit. -/
theorem strip_odd {x : ℕ} (odd : Odd x) :
    bits x=insert 0 (bits (x-1)) ∧ 0∉bits (x-1) ∧ (bits (x-1)).card+1=(bits x).card := by
  obtain ⟨m,hm⟩ := odd
  rw [show x=2*m+1 by omega,Nat.add_sub_cancel]
  have nz : 0∉bits (2*m) := by simp [bits]
  have eq : bits (2*m+1)=insert 0 (bits (2*m)) := by simp [bits]
  exact ⟨eq,nz,by rw [eq,card_insert_of_not_mem nz]⟩

/-- For the original factors below a power of two, strip the mandatory
zeroth bits and test all pairs of remaining positions against the product. -/
theorem odd_complement_pairs {h T x y : ℕ} (ox : Odd x) (oy : Odd y)
    (hx : x≤2^h) (hy : y≤2^h)
    (budget : ((bits x).card-1)*((bits y).card-1)≤T) (small : T<h) :
    ∀ i∈(bits x).erase 0, ∀ j∈(bits y).erase 0, Compatible ((2^h-x)*(2^h-y)) h T (i+j) := by
  obtain ⟨ex,nx,cx⟩ := strip_odd ox
  obtain ⟨ey,ny,cy⟩ := strip_odd oy
  have bx : (bits x).card-1=(bits (x-1)).card := by omega
  have by' : (bits y).card-1=(bits (y-1)).card := by omega
  rw [bx,by'] at budget
  have cover := (complement_pairs (Nat.sub_le_sub_right hx 1) (Nat.sub_le_sub_right hy 1) budget small).2
  have xpos := ox.pos
  have ypos := oy.pos
  rw [show 2^h-1-(x-1)=2^h-x by omega,show 2^h-1-(y-1)=2^h-y by omega] at cover
  simpa only [ex,ey,erase_insert nx,erase_insert ny] using cover

/-- At four raw terms and width four, the two nonzero complements generate
all four cyclic positions. Their residue is zero even for distinct prime factors. -/
theorem budget_boundary : bits 12={2,3} ∧ bits 10={1,3} ∧
    (15-12)*(15-10)=3*5 ∧ ¬Compatible 15 4 4 3 := by
  have two (i j : ℕ) (ne : i≠j) : bits (2^i+2^j)={i,j} := by
    simpa [bits,ne] using toFinset_bitIndices_twoPowSum ({i,j}:Finset ℕ)
  refine ⟨two 2 3 (by decide),two 1 3 (by decide),by decide,?_⟩
  norm_num [Compatible,bits]

end PrimeFactors.CyclicComplementCarryPositions
