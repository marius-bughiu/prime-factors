import PrimeFactors.CarryFreeRadixProduct
import PrimeFactors.BoundedMultiplierPrimeControl

/-! # A range of carry-free radices for one constructed product

The same low blocks work at every width from 520 through 996. Moving the
radix only rescales the two leading blocks by a common power of two, so the
ordering of the mixed products stays fixed. -/

namespace PrimeFactors.CarryFreeRadixWindow

open BoundedMultiplierPrimeControl
open CarryFreeRadixProduct (readout readout_eq)

set_option exponentiation.threshold 4096

private def highP (k : ℕ) := 205526783 * 2 ^ (996 - k)
private def highQ (k : ℕ) := 239528421 * 2 ^ (996 - k)

private theorem representations {k : ℕ} (hi : k ≤ 996) :
    p = highP k * 2^k + 12519 ∧ q = highQ k * 2^k + 11287 := by
  have scale : (2 : ℕ)^(996-k) * 2^k = 2^996 := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  constructor
  · rw [highP, Nat.mul_assoc, scale]
    decide +kernel
  · rw [highQ, Nat.mul_assoc, scale]
    decide +kernel

private theorem carry_bounds {k : ℕ} (lo : 520 ≤ k) :
    12519 * 11287 < 2^k ∧ highP k * 11287 + 12519 * highQ k < 2^k := by
  have scale : (2 : ℕ)^(996-k) ≤ 2^476 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have base : (2 : ℕ)^520 ≤ 2^k := Nat.pow_le_pow_right (by decide) lo
  constructor
  · exact lt_of_lt_of_le (by decide +kernel : 12519*11287 < (2 : ℕ)^520) base
  · calc
      highP k * 11287 + 12519 * highQ k
          = (205526783*11287 + 12519*239528421) * 2^(996-k) := by
              dsimp only [highP, highQ]
              ring
      _ ≤ (205526783*11287 + 12519*239528421) * 2^476 := Nat.mul_le_mul_left _ scale
      _ < 2^520 := by decide +kernel
      _ ≤ 2^k := base

private theorem coprime_leading {x a b B : ℕ} (prime : x.Prime) (repr : x = a*B+b)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) : x.Coprime a := by
  apply prime.coprime_iff_not_dvd.mpr
  apply Nat.not_dvd_of_pos_of_lt ha
  rw [repr]
  have := Nat.le_mul_of_pos_right a hB
  omega

/-- Every width in this interval returns the same certified prime. -/
theorem window {k : ℕ} (lo : 520 ≤ k) (hi : k ≤ 996) :
    readout (2^k) N = p := by
  obtain ⟨pEq, qEq⟩ := representations hi
  obtain ⟨low, middle⟩ := carry_bounds lo
  have weight : 0 < (2 : ℕ)^(996-k) := Nat.two_pow_pos _
  have base : 0 < (2 : ℕ)^k := Nat.two_pow_pos _
  have ap : 0 < highP k := Nat.mul_pos (by decide) weight
  have cp : 0 < highQ k := Nat.mul_pos (by decide) weight
  have order : highP k * 11287 < 12519 * highQ k := by
    calc
      highP k * 11287 = (205526783*11287) * 2^(996-k) := by unfold highP; ring
      _ < (12519*239528421) * 2^(996-k) := Nat.mul_lt_mul_of_pos_right (by decide) weight
      _ = 12519 * highQ k := by unfold highQ; ring
  exact (readout_eq pEq qEq (coprime_leading p_prime pEq ap (by decide) base)
      (coprime_leading q_prime qEq cp (by decide) base) low middle).trans (if_neg (not_le_of_gt order))

theorem window_size : (Finset.Icc 520 996).card = 477 := by
  rw [Nat.card_Icc]

/-- One radix width is computable from the bit length of the product. -/
theorem public_width : (N.log2 + 1 + 2) / 3 = 683 := by
  obtain ⟨_, _, _, _, lo, hi⟩ := widths
  have nz : N ≠ 0 := (Nat.mul_pos p_prime.pos q_prime.pos).ne'
  have := (Nat.le_log2 nz).mpr lo
  have := (Nat.log2_lt nz).mpr hi
  omega

theorem public_readout : readout (2^((N.log2 + 1 + 2) / 3)) N = p := by
  rw [public_width]
  exact window (by decide) (by decide)

/-- Both factors in the certificate are calculated from the public product. -/
theorem public_factorization :
    let d := readout (2^((N.log2 + 1 + 2) / 3)) N
    ExactFactorization N [d, N/d] := by
  dsimp only
  rw [public_readout, show N/p=q from Nat.mul_div_cancel_left q p_prime.pos]
  exact certified

end PrimeFactors.CarryFreeRadixWindow
