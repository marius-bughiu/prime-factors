import PrimeFactors.OrbitGlobalRepeat

/-! Necessary comparison cells after the full tail and period are known. -/

namespace PrimeFactors.OrbitRepeatLowerBound

open Finset OrbitGlobalRepeat

/-- The two periods `L` and `L/r` force a cell that accepts only the latter.
Both tails equal `m`, so this cell must begin at or after `m`. -/
theorem period_cell {m L r : ℕ} {Q : Finset (ℕ × ℕ)} (pos : 0 < L)
    (dist : distinguishes Q m L) (hr : r ∈ L.primeFactors) :
    ∃ c ∈ Q, m ≤ c.1 ∧ L/r ∣ c.2 ∧ ¬ L ∣ c.2 := by
  have prime := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have shortPos := Nat.div_pos (Nat.le_of_dvd pos rd) prime.pos
  have shortDvd := Nat.div_dvd_of_dvd rd
  have lcmEq := Nat.dvd_antisymm (Nat.lcm_dvd (dvd_refl L) shortDvd) (Nat.dvd_lcm_left L (L/r))
  by_contra absent
  have same (c) (hc : c ∈ Q) : hit m L c ↔ hit m (L/r) c := by
    refine ⟨fun h => ⟨h.1,shortDvd.trans h.2⟩,fun h => ⟨h.1,?_⟩⟩
    by_contra missing
    exact absent ⟨c,hc,h.1,h.2,missing⟩
  have equal := (dist m L m (L/r) pos shortPos (max_self m) lcmEq same).2
  exact (Nat.div_lt_self pos prime.one_lt).ne equal.symm

/-- With both periods equal to `L`, tails `m-1` and `m` force a cell
starting at `m-1` whose lag is a multiple of `L`. -/
theorem tail_cell {m L : ℕ} {Q : Finset (ℕ × ℕ)} (pos : 0 < L) (mp : 0 < m)
    (dist : distinguishes Q m L) : ∃ c ∈ Q, c.1 = m-1 ∧ L ∣ c.2 := by
  by_contra absent
  have same (c) (hc : c ∈ Q) : hit (m-1) L c ↔ hit m L c := by
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨(Nat.sub_le m 1).trans h.1,h.2⟩⟩
    by_contra small
    have bound := h.1
    exact absent ⟨c,hc,by omega,h.2⟩
  have equal := (dist (m-1) L m L pos pos (max_eq_right (Nat.sub_le m 1)) (Nat.lcm_self L) same).1
  omega

/-- `L/gcd(L,h)` identifies the unique prime for which lag `h` tests the
period `L/r` against `L`, even if `r` has higher multiplicity in `L`. -/
theorem period_label {L r h : ℕ} (pos : 0 < L) (hr : r ∈ L.primeFactors)
    (short : L/r ∣ h) (full : ¬ L ∣ h) : L / L.gcd h = r := by
  have prime := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have shortPos := Nat.div_pos (Nat.le_of_dvd pos rd) prime.pos
  have prod := Nat.div_mul_cancel rd
  obtain ⟨x,hx⟩ := short
  have cop : r.Coprime x := prime.coprime_iff_not_dvd.mpr (by
    rintro ⟨k,hk⟩
    exact full ⟨k,by rw [hx,hk,← Nat.mul_assoc,prod]⟩)
  have gcdEq : L.gcd h = L/r := calc
    L.gcd h = ((L/r)*r).gcd ((L/r)*x) := congrArg₂ Nat.gcd prod.symm hx
    _ = L/r := by rw [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]
  rw [gcdEq]
  exact (congrArg (fun n => n / (L/r)) prod.symm).trans (Nat.mul_div_cancel_left r shortPos)

/-- Every distinguishing menu needs a separate cell per distinct prime
of the full period and one more cell for a positive full tail. -/
theorem lower {m L : ℕ} {Q : Finset (ℕ × ℕ)} (pos : 0 < L) (dist : distinguishes Q m L) :
    L.primeFactors.card + (if m=0 then 0 else 1) ≤ Q.card := by
  classical
  let labels := Q.image (fun c => L / L.gcd c.2)
  have primes : L.primeFactors ⊆ labels := by
    intro r hr
    obtain ⟨c,hc,_,short,full⟩ := period_cell pos dist hr
    exact mem_image.mpr ⟨c,hc,period_label pos hr short full⟩
  have count : labels.card ≤ Q.card := card_image_le
  by_cases zero : m=0
  · simpa [zero] using (card_le_card primes).trans count
  obtain ⟨c,hc,_,full⟩ := tail_cell pos (Nat.pos_of_ne_zero zero) dist
  have extra : 1 ∈ labels := mem_image.mpr ⟨c,hc,by simp [Nat.gcd_eq_left full,Nat.div_self pos]⟩
  have combined : insert 1 L.primeFactors ⊆ labels := insert_subset extra primes
  have one : 1 ∉ L.primeFactors := fun h => (Nat.prime_of_mem_primeFactors h).ne_one rfl
  simpa [zero,card_insert_of_not_mem one] using (card_le_card combined).trans count

theorem exact_menu {m L : ℕ} (pos : 0<L) :
    (menu m L).card = L.primeFactors.card + (if m=0 then 0 else 1) :=
  le_antisymm (menu_size m L) (lower pos (menu_complete pos))

end PrimeFactors.OrbitRepeatLowerBound
