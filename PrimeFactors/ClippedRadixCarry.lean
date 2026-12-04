import PrimeFactors.RadixMiddleWindow

/-! # The raw radix candidate at a negative discriminant

Natural subtraction clips the discriminant to zero. A divisor at least as
large as the radix can divide the resulting integer only at one prescribed
multiple. -/
namespace PrimeFactors.ClippedRadixCarry

open CarryFreeRadixProduct Finset

def negative (B N : ℕ) : Prop := (middle B N)^2 < 4*high B N*low B N

def candidate (B N : ℕ) := high B N*B + cross B N

def clipped (B N : ℕ) := high B N*B + middle B N/2

/-- Two inequalities preserve both endpoints without truncated subtraction. -/
def window (p c A B d : ℕ) : Prop :=
  p*c*B ≤ p*d + A*B^2 ∧ p*d + A*B^2 < p*c*B + 2*B

theorem candidate_eq {B N : ℕ} (neg : negative B N) : candidate B N = clipped B N := by
  simp only [candidate, clipped, cross, Nat.sub_eq_zero_of_le neg.le, Nat.sqrt_zero, Nat.add_zero]

theorem sandwich {B N : ℕ} (bp : 0<B) :
    clipped B N * B ≤ N ∧ N < (clipped B N + B)*B :=
  RadixMiddleWindow.sandwich bp (Nat.div_le_self _ 2)

/-- Divisibility forces the multiple immediately below the other factor
in radix units. This also applies when either factor is composite. -/
theorem forced {p q B : ℕ} (bp : 0<B) (small : B≤p) (neg : negative B (p*q))
    (dvd : p∣candidate B (p*q)) : candidate B (p*q) = p*(q/B) := by
  rw [candidate_eq neg] at dvd ⊢
  exact RadixMiddleWindow.forced bp small (Nat.div_le_self _ 2) dvd

theorem clipped_div {B N : ℕ} (bp : 0<B) :
    clipped B N = (N + high B N*B^2)/(2*B) := by
  rw [show high B N*B^2=(high B N*B)*B by ring, Nat.mul_comm 2 B,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ bp, RadixMiddleWindow.quotient B N]
  unfold clipped
  omega

private theorem exact_floor {n h k : ℕ} (kp : 0<k) :
    n/k=h ↔ h*k≤n ∧ n<h*k+k := by
  rw [Nat.div_eq_iff kp]
  omega

private theorem clipped_iff_window {p q B : ℕ} (bp : 0<B) :
    clipped B (p*q)=p*(q/B) ↔ window p (q/B) (high B (p*q)) B (q%B) := by
  let c := q/B
  let d := q%B
  let A := high B (p*q)
  have repr : q=c*B+d := by
    rw [show c*B=B*(q/B) by exact Nat.mul_comm ..]
    exact (Nat.div_add_mod q B).symm
  have expand : p*q + A*B^2 = p*c*B+(p*d+A*B^2) := by
    calc
      _ = p*(c*B+d)+A*B^2 := congrArg (fun z => p*z+A*B^2) repr
      _ = _ := by ring
  have twice : p*c*(2*B)=p*c*B+p*c*B := by ring
  rw [clipped_div bp, exact_floor (Nat.mul_pos (by decide) bp)]
  change p*c*(2*B) ≤ p*q+A*B^2 ∧ p*q+A*B^2 < p*c*(2*B)+2*B ↔ _
  rw [expand,twice]
  change _ ↔ p*c*B ≤ p*d+A*B^2 ∧ p*d+A*B^2 < p*c*B+2*B
  omega

theorem dvd_iff {p q B : ℕ} (bp : 0<B) (small : B≤p) (neg : negative B (p*q)) :
    p∣candidate B (p*q) ↔ window p (q/B) (high B (p*q)) B (q%B) := by
  constructor
  · intro h
    exact (clipped_iff_window bp).mp ((candidate_eq neg).symm.trans (forced bp small neg h))
  · intro h
    rw [candidate_eq neg,(clipped_iff_window bp).mpr h]
    exact dvd_mul_right ..

theorem dvd_readout_iff {p q B : ℕ} (bp : 0<B) (small : B≤p) (neg : negative B (p*q)) :
    p ∣ readout B (p*q) ↔ window p (q/B) (high B (p*q)) B (q%B) := by
  change p ∣ (p*q).gcd (candidate B (p*q)) ↔ _
  rw [Nat.dvd_gcd_iff, and_iff_right (dvd_mul_right p q), dvd_iff bp small neg]

/-- Both divisor directions at the same public product. -/
theorem both {p q B : ℕ} (bp : 0<B) (small : B≤p) (ordered : p≤q) (neg : negative B (p*q)) :
    (p∣candidate B (p*q) ↔ window p (q/B) (high B (p*q)) B (q%B)) ∧
    (q∣candidate B (p*q) ↔ window q (p/B) (high B (p*q)) B (p%B)) := by
  refine ⟨dvd_iff bp small neg,?_⟩
  simpa only [Nat.mul_comm q p] using dvd_iff bp (small.trans ordered)
    (show negative B (q*p) by rwa [Nat.mul_comm q p])

/-- The distance between two allowed low blocks is strictly less than two
radix units after multiplication by the divisor. -/
theorem span {p c A B d e : ℕ} (first : window p c A B d) (second : window p c A B e) :
    p*e < p*d+2*B := by
  have := first.1
  have := second.2
  omega

theorem consecutive {p c A B d e : ℕ} (small : B≤p) (first : window p c A B d)
    (second : window p c A B e) : e≤d+1 := by
  have close := span first second
  by_contra! h
  have step := Nat.mul_le_mul_left p (show d+2≤e by omega)
  rw [Nat.mul_add] at step
  omega

/-- With the high coefficient, companion quotient and divisor fixed, at
most two low blocks satisfy the clipping inequalities. -/
theorem card_le_two {p c A B : ℕ} (small : B≤p) (D : Finset ℕ)
    (valid : ∀ d ∈ D, window p c A B d) : D.card ≤ 2 := by
  rcases D.eq_empty_or_nonempty with rfl|hn
  · decide
  let d := D.min' hn
  have sub : D ⊆ Icc d (d+1) := by
    intro x hx
    exact mem_Icc.mpr ⟨D.min'_le x hx, consecutive small (valid d (D.min'_mem hn)) (valid x hx)⟩
  calc
    D.card ≤ (Icc d (d+1)).card := card_le_card sub
    _ = 2 := by rw [Nat.card_Icc]; omega

/-- At an even radix the low block of an odd factor is odd, so at most one
eligible low block lies in the same window. -/
theorem card_le_one_odd {p c A B : ℕ} (small : B≤p) (D : Finset ℕ)
    (valid : ∀ d ∈ D, window p c A B d) (odd : ∀ d ∈ D, Odd d) : D.card ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  have ed := consecutive small (valid d hd) (valid e he)
  have de := consecutive small (valid e he) (valid d hd)
  obtain ⟨u,hu⟩ := odd d hd
  obtain ⟨v,hv⟩ := odd e he
  omega

end PrimeFactors.ClippedRadixCarry
