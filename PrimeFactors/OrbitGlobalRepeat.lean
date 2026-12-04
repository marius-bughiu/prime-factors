import PrimeFactors.OrbitShapeSchedule
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-! Comparisons after the first repeat of the full sampled sequence has
revealed its tail and period. A cell consists of a starting index and a lag. -/

namespace PrimeFactors.OrbitGlobalRepeat

open Finset

abbrev hit := OrbitShapeSchedule.Hit

def distinguishes (Q : Finset (ℕ × ℕ)) (m L : ℕ) : Prop :=
  ∀ mu a nu b : ℕ, 0<a → 0<b → max mu nu=m → Nat.lcm a b=L →
    (∀ c∈Q, hit mu a c ↔ hit nu b c) → mu=nu ∧ a=b

/-- Local repeats in both coordinates give exactly the full tail and period. -/
theorem full_repeat {mu nu a b : ℕ} (c : ℕ × ℕ) :
    hit (max mu nu) (Nat.lcm a b) c ↔ hit mu a c ∧ hit nu b c := by
  simp only [hit, OrbitShapeSchedule.Hit, max_le_iff, Nat.lcm_dvd_iff]
  tauto

/-- Reading a history up to its first equal pair gives both global indices. -/
theorem first_full {m L i d : ℕ} (dp : 0 < d) (eq : hit m L (i,d)) :
    m + L ≤ i + d ∧ (m + L = i + d → m = i ∧ L = d) := by
  have left := eq.1
  have right := Nat.le_of_dvd dp eq.2
  change m ≤ i at left
  change L ≤ d at right
  omega

noncomputable def periodCells (m L : ℕ) : Finset (ℕ × ℕ) :=
  L.primeFactors.image (fun r => (m,L/r))

noncomputable def menu (m L : ℕ) : Finset (ℕ × ℕ) :=
  if m=0 then periodCells m L else insert (m-1,L) (periodCells m L)

theorem menu_size (m L : ℕ) : (menu m L).card ≤ L.primeFactors.card + (if m=0 then 0 else 1) := by
  have size : (periodCells m L).card ≤ L.primeFactors.card := card_image_le
  by_cases z : m=0
  · simpa [menu,z] using size
  · simpa [menu,z] using (card_insert_le (m-1,L) (periodCells m L)).trans
      (Nat.add_le_add_right size 1)

/-- If a divisor is proper, dividing the observed period by some prime
still leaves a multiple of that divisor. -/
private theorem shortened {a L : ℕ} (al : a ∣ L) (different : a ≠ L) (pos : 0 < L) :
    ∃ r ∈ L.primeFactors, a ∣ L/r := by
  obtain ⟨k,eq⟩ := al
  have kn : k ≠ 1 := fun e => different (by simpa [e] using eq.symm)
  obtain ⟨r,prime,rk⟩ := Nat.exists_prime_and_dvd kn
  have ra : r*a ∣ L := by
    obtain ⟨t,kt⟩ := rk
    refine ⟨t,?_⟩
    rw [eq,kt]
    ac_rfl
  have rl := (dvd_mul_right r a).trans ra
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨prime,rl,pos.ne'⟩,(Nat.dvd_div_iff_mul_dvd rl).mpr ra⟩

/-- After one full repeat, one tail comparison and one comparison for
each distinct prime divisor of the period suffice to detect a difference. -/
theorem menu_complete {m L : ℕ} (lp : 0 < L) : distinguishes (menu m L) m L := by
  intro mu a nu b ap bp mt period same
  have ml := (le_max_left mu nu).trans mt.le
  have nl := (le_max_right mu nu).trans mt.le
  have al : a ∣ L := period ▸ Nat.dvd_lcm_left a b
  have bl : b ∣ L := period ▸ Nat.dvd_lcm_right a b
  have tests (r : ℕ) (hr : r ∈ L.primeFactors) : (a ∣ L/r ↔ b ∣ L/r) := by
    have cell : (m,L/r) ∈ periodCells m L := mem_image.mpr ⟨r,hr,rfl⟩
    have inc : (m,L/r) ∈ menu m L := by
      by_cases z : m=0 <;> simp [menu,z] at cell ⊢ <;> tauto
    simpa [hit,OrbitShapeSchedule.Hit,ml,nl] using same _ inc
  have impossible (r : ℕ) (hr : r ∈ L.primeFactors) : ¬ a ∣ L/r := by
    intro pass
    have both := Nat.lcm_dvd pass ((tests r hr).mp pass)
    rw [period] at both
    have div := (Nat.mem_primeFactors.mp hr).2.1
    exact (not_le_of_gt (Nat.div_lt_self lp (Nat.prime_of_mem_primeFactors hr).one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd lp div) (Nat.prime_of_mem_primeFactors hr).pos) both)
  have ea : a=L := by
    apply Classical.byContradiction
    intro neq
    obtain ⟨r,hr,pass⟩ := shortened al neq lp
    exact impossible r hr pass
  have eb : b=L := by
    apply Classical.byContradiction
    intro neq
    obtain ⟨r,hr,pass⟩ := shortened bl neq lp
    exact impossible r hr ((tests r hr).mpr pass)
  refine ⟨?_,ea.trans eb.symm⟩
  by_cases zero : m=0
  · omega
  have cell : (m-1,L) ∈ menu m L := by simp [menu,zero]
  have tails : mu≤m-1 ↔ nu≤m-1 := by simpa [hit,OrbitShapeSchedule.Hit,al,bl] using same _ cell
  omega

/-- Every chosen cell ends by the first full-repeat endpoint. -/
theorem within {m L : ℕ} (lp : 0<L) {c : ℕ × ℕ} (hc : c ∈ menu m L) :
    0<c.2 ∧ c.1+c.2≤m+L := by
  have per (h : c∈periodCells m L) : 0<c.2 ∧ c.1+c.2≤m+L := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact ⟨Nat.div_pos (Nat.le_of_dvd lp (Nat.dvd_of_mem_primeFactors hr))
      (Nat.prime_of_mem_primeFactors hr).pos, Nat.add_le_add_left (Nat.div_le_self L r) m⟩
  by_cases z : m=0
  · exact per (by simpa [menu,z] using hc)
  · simp only [menu,if_neg z,mem_insert] at hc
    rcases hc with rfl|h
    · exact ⟨lp,Nat.add_le_add_right (Nat.sub_le m 1) L⟩
    · exact per h

end PrimeFactors.OrbitGlobalRepeat
