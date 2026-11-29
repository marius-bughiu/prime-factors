import PrimeFactors.WedgeColumns

/-! # Cardinality of the core of two lattice wedge charts

The larger coordinate cuts the region into complete columns, followed by
columns descending from the line a + b = K. Counting uses only the two
linear boundaries.
-/

namespace PrimeFactors.WedgeChartCore

open Finset
open private PrimeFactors.WedgeColumns.triangle from PrimeFactors.WedgeColumns

/-- Strict positive wedge bounded by its larger coordinate and the coordinate sum. -/
noncomputable def core (B K : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 B) ×ˢ (Ioc 0 B)).filter fun p => p.1 < p.2 ∧ p.1 + p.2 ≤ K

@[simp] theorem mem_core {B K : ℕ} {p : ℕ × ℕ} :
    p ∈ core B K ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B ∧ p.1 + p.2 ≤ K := by
  simp only [core, mem_filter, mem_product, mem_Ioc]
  omega

private theorem column_size {B K b : ℕ} (hb : b ∈ Ioc 0 B) (hBK : B ≤ K) :
    ((core B K).filter fun p => p.2 = b).card = min (b-1) (K-b) := by
  have bounds := mem_Ioc.mp hb
  have column : (core B K).filter (fun p => p.2 = b) =
      (Ioc 0 (min (b-1) (K-b))).image (fun a => (a,b)) := by
    ext ⟨a,c⟩
    simp only [mem_filter, mem_core, mem_image, mem_Ioc, le_min_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨pos, lt, _, total⟩, rfl⟩
      exact ⟨a, ⟨pos, by omega, by omega⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨pos, low, high⟩, rfl, rfl⟩
      exact ⟨⟨pos, by omega, bounds.2, by omega⟩, rfl⟩
  rw [column, card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),
    Nat.card_Ioc, Nat.sub_zero]

/-- Reverse the descending columns. The height at b = B-i is (K-B)+i. -/
private theorem descending {t B K : ℕ} (tB : t ≤ B) (BK : B ≤ K) :
    (∑ b ∈ Ioc t B, (K-b)) = (B-t)*(K-B) + (B-t)*(B-t-1)/2 := by
  have reverse : Ioc t B = (range (B-t)).image (fun i => B-i) := by
    ext b
    simp only [mem_Ioc, mem_image, mem_range]
    constructor
    · rintro ⟨gt, le⟩
      exact ⟨B-b, by omega, by omega⟩
    · rintro ⟨i, small, rfl⟩
      omega
  rw [reverse, sum_image]
  · calc
      ∑ i ∈ range (B-t), (K-(B-i)) =
          ∑ i ∈ range (B-t), ((K-B)+i) := by
            apply sum_congr rfl
            intro i hi
            have := mem_range.mp hi
            omega
      _ = _ := by rw [sum_add_distrib, sum_range_id]; simp
  · intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega

/-- Through t = min(B, ⌊(K+1)/2⌋), each positive column b contains b−1
points. Beyond t it contains K−b, including a last height of zero when B=K. -/
theorem core_count {B K : ℕ} (hBK : B ≤ K) :
    let t := min B ((K+1)/2)
    (core B K).card = t*(t-1)/2 + (B-t)*(K-B) + (B-t)*(B-t-1)/2 := by
  let t := min B ((K+1)/2)
  let height := fun b : ℕ => min (b-1) (K-b)
  have tB : t ≤ B := min_le_left _ _
  have maps : (core B K).toSet.MapsTo Prod.snd (Ioc 0 B) := by
    intro p hp
    obtain ⟨pos, lt, le, _⟩ := mem_core.mp hp
    exact mem_Ioc.mpr ⟨pos.trans lt, le⟩
  have below (b : ℕ) (hb : b ∈ Ioc 0 t) : height b = b-1 := by
    have bounds := mem_Ioc.mp hb
    have cut : t ≤ (K+1)/2 := min_le_right _ _
    exact min_eq_left (by omega)
  have above (b : ℕ) (hb : b ∈ Ioc t B) : height b = K-b := by
    have bounds := mem_Ioc.mp hb
    change min B ((K+1)/2) < b ∧ b ≤ B at bounds
    exact min_eq_right (by omega)
  change (core B K).card = t*(t-1)/2 + (B-t)*(K-B) + (B-t)*(B-t-1)/2
  rw [card_eq_sum_card_fiberwise maps, sum_congr rfl (fun _ hb => column_size hb hBK),
    ←sum_Ioc_consecutive height (Nat.zero_le t) tB, sum_congr rfl below,
    PrimeFactors.WedgeColumns.triangle, sum_congr rfl above, descending tB hBK, Nat.add_assoc]

end PrimeFactors.WedgeChartCore
