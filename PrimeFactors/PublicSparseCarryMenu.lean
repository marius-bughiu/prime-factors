import PrimeFactors.SparseProductPositions

/-! A single menu determined by the product, a maximum weight, and a
carry budget. The product determines the bit width for balanced factors. -/
namespace PrimeFactors.PublicSparseCarryMenu

open Finset BinaryCarryLocalization SparseProductPositions

def top (N : ℕ) := N.log2/2

/-- Only whole numbers of partner bits are possible for a given weight. -/
noncomputable def termBudget (N D w : ℕ) := w*(((bits N).card+D)/w)

noncomputable def menu (N D W : ℕ) : Finset ℕ :=
  (Icc 2 W).biUnion fun w => candidates N (termBudget N D w) (top N) w

theorem balanced_top {h p q : ℕ} (pl : 2^h≤p) (ql : 2^h≤q)
    (pu : p<2^(h+1)) (qu : q<2^(h+1)) : top (p*q)=h := by
  have pos := Nat.mul_pos ((Nat.two_pow_pos h).trans_le pl) ((Nat.two_pow_pos h).trans_le ql)
  have low := Nat.mul_le_mul pl ql
  have high := Nat.mul_lt_mul_of_lt_of_le pu qu.le (Nat.two_pow_pos (h+1))
  rw [←pow_add] at low high
  have := (Nat.le_log2 pos.ne').mpr low
  have := (Nat.log2_lt pos.ne').mpr high
  unfold top
  omega

/-- Completeness needs only a bound on the loss from binary carries and
a bound on one factor's weight. Neither factor's actual weight enters the menu. -/
theorem complete {p q h D W : ℕ} (op : Odd p) (oq : Odd q) (nonzero : 0<h)
    (pl : 2^h≤p) (ql : 2^h≤q) (pu : p<2^(h+1)) (qu : q<2^(h+1))
    (weight : (bits p).card∈Icc 2 W)
    (loss : (bits p).card*(bits q).card-(bits (p*q)).card≤D) :
    p∈menu (p*q) D W := by
  let w := (bits p).card
  have wp : 0<w := by have := (mem_Icc.mp weight).1; dsimp [w]; omega
  have enough : (bits q).card≤((bits (p*q)).card+D)/w := by
    apply (Nat.le_div_iff_mul_le wp).mpr
    rw [Nat.mul_comm]
    dsimp [w]
    omega
  apply mem_biUnion.mpr
  refine ⟨w,weight,?_⟩
  rw [balanced_top pl ql pu qu]
  exact SparseProductPositions.complete op oq nonzero pl pu rfl (Nat.mul_le_mul_left w enough)

/-- A finite cost in divisibility trials using public data only. -/
theorem capacity (N D W : ℕ) : (menu N D W).card≤
    ∑ w∈Icc 2 W, (interior N (termBudget N D w) (top N)).card.choose (w-2) := by
  unfold menu
  simpa only [candidates_card] using (card_biUnion_le (s:=Icc 2 W)
    (t:=fun w => candidates N (termBudget N D w) (top N) w))

end PrimeFactors.PublicSparseCarryMenu
