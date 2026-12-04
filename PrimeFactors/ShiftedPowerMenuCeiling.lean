import PrimeFactors.FrobeniusFixedCounts
import Mathlib.Tactic

/-! Simultaneous bounds on every allowed exponent for a fixed pair of
uniform cyclic-group elements. The allowed set can be infinite. -/
namespace PrimeFactors.ShiftedPowerMenuCeiling

open Finset
open scoped Classical

/-- Pairs for which some allowed multiplier takes at least one coordinate
to the identity. Existence is quantified separately at each pair. -/
noncomputable def hits (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (K : Set ℕ) : Finset (G×H) :=
  univ.filter (fun z => ∃ k∈K, z.1^k=1 ∨ z.2^k=1)

/-- Probability of the union of independent events of probabilities `1/A`
and `1/B`. The counting theorems use positive integer indices. -/
noncomputable def ceiling (A B : ℕ) : ℚ := 1/(A:ℚ) + 1/(B:ℚ) - 1/((A:ℚ)*B)

private noncomputable def roots (G : Type*) [Group G] [Fintype G] (d : ℕ) : Finset G :=
  univ.filter (fun x => x^d=1)

private noncomputable def cover (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (a b : ℕ) : Finset (G×H) :=
  (roots G a ×ˢ univ) ∪ (univ ×ˢ roots H b)

private theorem mem_cover {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    {a b : ℕ} {z : G×H} : z∈cover G H a b ↔ z.1^a=1 ∨ z.2^b=1 := by
  simp [cover,roots]

private theorem forced {G : Type*} [Group G] [Fintype G] {A k : ℕ} {x : G}
    (div : A∣Fintype.card G) (avoid : A.Coprime k) (hit : x^k=1) : x^(Fintype.card G/A)=1 := by
  have cop := Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hit) avoid
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_div_iff_mul_dvd div).mpr
    (cop.mul_dvd_of_dvd_of_dvd div orderOf_dvd_card))

private theorem subset_cover {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    {A B : ℕ} {K : Set ℕ} (ad : A∣Fintype.card G) (bd : B∣Fintype.card H)
    (avoids : ∀ k∈K, A.Coprime k ∧ B.Coprime k) :
    hits G H K ⊆ cover G H (Fintype.card G/A) (Fintype.card H/B) := by
  intro z hz
  obtain ⟨k,hk,h⟩ := (mem_filter.mp hz).2
  exact mem_cover.mpr (h.imp (forced ad (avoids k hk).1) (forced bd (avoids k hk).2))

private theorem root_size (F : Type*) [Group F] [Fintype F] [IsCyclic F] {d : ℕ} (dv : d∣Fintype.card F) :
    (roots F d).card=d := by
  classical
  convert (FrobeniusFixedCounts.cyclic_count F d).trans (Nat.gcd_eq_left dv) using 1

private theorem cover_rate (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    {A B : ℕ} (ad : A∣Fintype.card G) (bd : B∣Fintype.card H) :
    ((cover G H (Fintype.card G/A) (Fintype.card H/B)).card : ℚ)/(Fintype.card G*Fintype.card H) = ceiling A B := by
  classical
  let r := Fintype.card G
  let s := Fintype.card H
  let a := r/A
  let b := s/B
  have ap : 0<A := Nat.pos_of_dvd_of_pos ad Fintype.card_pos
  have bp : 0<B := Nat.pos_of_dvd_of_pos bd Fintype.card_pos
  have aPos : 0<a := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos ad) ap
  have bPos : 0<b := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos bd) bp
  have ar : A*a=r := Nat.mul_div_cancel' ad
  have bs : B*b=s := Nat.mul_div_cancel' bd
  have ca : (roots G a).card=a := root_size G (Nat.div_dvd_of_dvd ad)
  have cb : (roots H b).card=b := root_size H (Nat.div_dvd_of_dvd bd)
  have exactCount : (cover G H a b).card+a*b = a*s+r*b := by
    simpa only [cover,product_inter_product,inter_univ,univ_inter,card_product,card_univ,ca,cb] using
      card_union_add_card_inter (roots G a ×ˢ (univ : Finset H)) (univ ×ˢ roots H b)
  have eq : ((cover G H a b).card : ℚ)+(a:ℚ)*b = a*(s:ℚ)+(r:ℚ)*b := by exact_mod_cast exactCount
  change ((cover G H a b).card : ℚ)/((r:ℚ)*s) = _
  rw [←ar,←bs] at eq ⊢
  push_cast at eq ⊢
  have size : ((cover G H a b).card : ℚ) = (a:ℚ)*b*((A:ℚ)+B-1) := by linarith only [eq]
  rw [size,ceiling]
  field_simp
  ring

/-- One bound for the union over all allowed multipliers, including a
seed-dependent choice. Composite protected indices are also allowed. -/
theorem menu_bound (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    {A B : ℕ} {K : Set ℕ} (ad : A∣Fintype.card G) (bd : B∣Fintype.card H)
    (avoids : ∀ k∈K, A.Coprime k ∧ B.Coprime k) :
    ((hits G H K).card : ℚ)/(Fintype.card G*Fintype.card H) ≤ ceiling A B := by
  rw [←cover_rate G H ad bd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (subset_cover ad bd avoids)) (by positivity)

/-- Avoiding a prime also protects its full power in the local group order. -/
theorem prime_power_bound (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    {L M u v : ℕ} {K : Set ℕ} (lp : L.Prime) (mp : M.Prime) (ld : L^u∣Fintype.card G) (md : M^v∣Fintype.card H)
    (avoids : ∀ k∈K, ¬L∣k ∧ ¬M∣k) :
    ((hits G H K).card : ℚ)/(Fintype.card G*Fintype.card H) ≤ ceiling (L^u) (M^v) :=
  menu_bound G H ld md (fun k hk => ⟨(lp.coprime_iff_not_dvd.mpr (avoids k hk).1).pow_left _,
    (mp.coprime_iff_not_dvd.mpr (avoids k hk).2).pow_left _⟩)

theorem prime_bound (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    {L M : ℕ} {K : Set ℕ} (lp : L.Prime) (mp : M.Prime) (ld : L∣Fintype.card G) (md : M∣Fintype.card H)
    (avoids : ∀ k∈K, ¬L∣k ∧ ¬M∣k) :
    ((hits G H K).card : ℚ)/(Fintype.card G*Fintype.card H) ≤ ceiling L M :=
  menu_bound G H ld md (fun k hk => ⟨lp.coprime_iff_not_dvd.mpr (avoids k hk).1,
    mp.coprime_iff_not_dvd.mpr (avoids k hk).2⟩)

/-- An allowed multiple of each complementary group order attains the
bound. The two multiples need not be the same member of the menu. -/
theorem attainable (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    {A B : ℕ} {K : Set ℕ} (ad : A∣Fintype.card G) (bd : B∣Fintype.card H)
    (avoids : ∀ k∈K, A.Coprime k ∧ B.Coprime k)
    (left : ∃ k∈K, (Fintype.card G/A)∣k) (right : ∃ k∈K, (Fintype.card H/B)∣k) :
    ((hits G H K).card : ℚ)/(Fintype.card G*Fintype.card H) = ceiling A B := by
  have eq : hits G H K = cover G H (Fintype.card G/A) (Fintype.card H/B) := by
    apply Subset.antisymm (subset_cover ad bd avoids)
    intro z hz
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_cover.mp hz with h|h
    · obtain ⟨k,hk,d⟩ := left
      exact ⟨k,hk,Or.inl (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans d))⟩
    · obtain ⟨k,hk,d⟩ := right
      exact ⟨k,hk,Or.inr (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans d))⟩
  rw [eq,cover_rate G H ad bd]

/-- Pairs for which some allowed multiplier takes exactly one coordinate
to the identity. -/
noncomputable def proper (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (K : Set ℕ) : Finset (G×H) :=
  univ.filter (fun z => ∃ k∈K, (z.1^k=1 ↔ z.2^k≠1))

/-- The identity pair always belongs to the subgroup cover and can never
produce a proper split, so it can also be subtracted from the proper count. -/
theorem proper_bound (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    {A B : ℕ} {K : Set ℕ} (ad : A∣Fintype.card G) (bd : B∣Fintype.card H)
    (avoids : ∀ k∈K, A.Coprime k ∧ B.Coprime k) :
    (((proper G H K).card : ℚ)+1)/(Fintype.card G*Fintype.card H) ≤ ceiling A B := by
  classical
  have sub : proper G H K ⊆ hits G H K := by
    intro z hz
    obtain ⟨k,hk,separate⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,k,hk,(em (z.2^k=1)).elim Or.inr (fun miss => Or.inl (separate.mpr miss))⟩
  have coverSub : insert (1,1) (proper G H K) ⊆ cover G H (Fintype.card G/A) (Fintype.card H/B) :=
    insert_subset (mem_cover.mpr (Or.inl (one_pow _))) (sub.trans (subset_cover ad bd avoids))
  have fresh : (1,1) ∉ proper G H K := by simp [proper]
  have bound := card_le_card coverSub
  rw [card_insert_of_not_mem fresh] at bound
  rw [←cover_rate G H ad bd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end PrimeFactors.ShiftedPowerMenuCeiling
