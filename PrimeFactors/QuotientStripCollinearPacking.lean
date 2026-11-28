import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-!
# Simultaneously close coordinates in a collinear class

Among more than `s` points in an integer rectangle of spans `A,B`, pigeonhole
in each coordinate gives two possibly different close pairs. Their parallel
displacements ensure that one pair satisfies both floor bounds.
-/

namespace PrimeFactors.QuotientStripCollinearPacking

private theorem close_coordinate {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℤ)
    {A s : ℕ} {lo : ℤ} (hs : 0 < s) (many : s < P.card)
    (bounds : ∀ t ∈ P, lo ≤ f t ∧ f t ≤ lo+A) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (f q-f p).natAbs ≤ A/s := by
  let block := A/s + 1
  let offset (t : α) := (f t-lo).toNat
  have block_pos : 0 < block := Nat.succ_pos _
  have offset_le (t) (ht : t ∈ P) : offset t ≤ A := by
    dsimp [offset]
    have hy := bounds t ht
    omega
  have maps (t) (ht : t ∈ P) : offset t / block ∈ Finset.range s := by
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul block_pos).2
    exact (offset_le t ht).trans_lt (Nat.lt_mul_div_succ A hs)
  obtain ⟨p, hp, q, hq, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using many : (Finset.range s).card < P.card) maps
  refine ⟨p, hp, q, hq, ne, ?_⟩
  have pmod := Nat.mod_lt (offset p) block_pos
  have qmod := Nat.mod_lt (offset q) block_pos
  have pd := Nat.mod_add_div (offset p) block
  have qd := Nat.mod_add_div (offset q) block
  change offset p / block = offset q / block at same
  rw [same] at pd
  have pb := bounds p hp
  have qb := bounds q hq
  have block_eq : block = A/s + 1 := rfl
  have d₁ : offset q ≤ offset p + A/s := by omega
  have d₂ : offset p ≤ offset q + A/s := by omega
  dsimp [offset] at d₁ d₂
  omega

/-- Two of the points in a collinear integer class are close in both coordinates. -/
theorem close_displacement {P : Finset (ℤ × ℤ)} {A B s : ℕ} {x₀ y₀ : ℤ}
    (hs : 0 < s) (many : s < P.card)
    (bounds : ∀ t ∈ P, x₀ ≤ t.1 ∧ t.1 ≤ x₀+A ∧ y₀ ≤ t.2 ∧ t.2 ≤ y₀+B)
    (xi : Set.InjOn Prod.fst (↑P : Set (ℤ × ℤ)))
    (yi : Set.InjOn Prod.snd (↑P : Set (ℤ × ℤ)))
    (line : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      (b.1-a.1)*(c.2-a.2) = (b.2-a.2)*(c.1-a.1)) :
    ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ (q.1-p.1).natAbs ≤ A/s ∧
      0 < (q.2-p.2).natAbs ∧ (q.2-p.2).natAbs ≤ B/s := by
  have finish (p q : ℤ × ℤ) (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
      (hx : (q.1-p.1).natAbs ≤ A/s) (hy : (q.2-p.2).natAbs ≤ B/s) :
      ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ (q.1-p.1).natAbs ≤ A/s ∧
        0 < (q.2-p.2).natAbs ∧ (q.2-p.2).natAbs ≤ B/s := by
    have xne : p.1 ≠ q.1 := fun h => ne (xi hp hq h)
    have yne : p.2 ≠ q.2 := fun h => ne (yi hp hq h)
    rcases lt_or_gt_of_ne xne with lt | gt
    · exact ⟨p, hp, q, hq, lt, hx, by omega, hy⟩
    · exact ⟨q, hq, p, hp, gt, by omega, by omega, by omega⟩
  obtain ⟨a, ha, b, hb, nab, hx⟩ := close_coordinate P Prod.fst hs many
    (fun t ht => ⟨(bounds t ht).1, (bounds t ht).2.1⟩)
  by_cases hy : (b.2-a.2).natAbs ≤ B/s
  · exact finish a b ha hb nab hx hy
  obtain ⟨c, hc, d, hd, ncd, hy'⟩ := close_coordinate P Prod.snd hs many
    (fun t ht => (bounds t ht).2.2)
  have parallel : (b.1-a.1)*(d.2-c.2) = (b.2-a.2)*(d.1-c.1) := by
    linear_combination line a ha b hb d hd - line a ha b hb c hc
  have eq := congrArg Int.natAbs parallel
  simp only [Int.natAbs_mul] at eq
  have bound : (b.2-a.2).natAbs * (d.1-c.1).natAbs ≤ (b.2-a.2).natAbs * (b.1-a.1).natAbs := by
    rw [←eq, Nat.mul_comm (b.1-a.1).natAbs]
    exact Nat.mul_le_mul_right _ (by omega)
  exact finish c d hc hd ncd ((Nat.le_of_mul_le_mul_left bound (by omega)).trans hx) hy'

end PrimeFactors.QuotientStripCollinearPacking
