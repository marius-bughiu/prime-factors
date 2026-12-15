import PrimeFactors.WideModulus
import Mathlib.Data.Nat.Prime.Factorial

/-! A fixed family of small prime bases. The 85-element subsets are
counted in the proof but are never enumerated by the search. -/

namespace PrimeFactors.TiltedPrimes
open Finset
set_option exponentiation.threshold 2048

/-- All 450 primes through 3181, including 2. Above 56 one gcd with 56!
tests every possible divisor up to the square root in a single step. -/
noncomputable def bases : Finset ℕ := (range 3182).filter fun a =>
  if a ≤ 56 then a.Prime else a.Coprime (Nat.factorial 56)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
theorem bases_card : bases.card = 450 := by decide +kernel

theorem bases_prime {a : ℕ} (ha : a ∈ bases) : a.Prime := by
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  split at h
  · exact h
  · have cutoff : a.sqrt < 57 := Nat.sqrt_lt.mpr ((mem_range.mp ha).trans (by decide))
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro m low high div
    have := Nat.eq_one_of_dvd_coprimes h div (Nat.dvd_factorial (by omega) (by omega))
    omega

theorem mem_bases {a : ℕ} : a ∈ bases ↔ a < 3182 ∧ a.Prime := by
  refine ⟨fun h => ⟨mem_range.mp (mem_filter.mp h).1,bases_prime h⟩,?_⟩
  rintro ⟨small,prime⟩
  refine mem_filter.mpr ⟨mem_range.mpr small,?_⟩
  split
  · exact prime
  · exact prime.coprime_iff_not_dvd.mpr fun h => by have := prime.dvd_factorial.mp h; omega

theorem bases_size {a : ℕ} (ha : a ∈ bases) : a ≤ 4096 :=
  (mem_range.mp (mem_filter.mp ha).1).le.trans (by decide)

theorem product_cap : (4096:ℕ)^85 < 2^1023 := by decide +kernel

theorem many : 2^310 < bases.card.choose 85 := by
  rw [bases_card,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- A set of one fewer base falls short for this fixed subset size. -/
theorem one_fewer : (449:ℕ).choose 85 ≤ 2^310 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- A common exponent killing the lifted bases must exceed 2^310. -/
theorem exponent_bound {p D : ℕ} (hp : p.Prime) (width : 2^1023 ≤ p) (pos : 0 < D)
    (b : ℕ → (ZMod p)ˣ) (lift : ∀ a ∈ bases, (b a : ZMod p) = (a : ZMod p))
    (killed : ∀ a ∈ bases, b a ^ D = 1) :
    2^310 < D := by
  have bound := wideModulus_order_obstruction (Q := 1) hp pos (product_cap.trans_le width)
    bases (fun _ ha => bases_prime ha) (fun _ ha => bases_size ha) b lift
    (fun a ha => by rw [pow_one,killed a ha])
  rw [Nat.gcd_one_right, one_mul] at bound
  exact many.trans_le bound

/-- The same result for direct modular powering, with no supplied unit lifts. -/
theorem exponent_bound_of_pow {p D : ℕ} (hp : p.Prime) (width : 2^1023 ≤ p) (pos : 0 < D)
    (killed : ∀ a ∈ bases, (a : ZMod p)^D = 1) : 2^310 < D := by
  letI : Fact p.Prime := ⟨hp⟩
  let b := fun a : ℕ => if h : (a : ZMod p) = 0 then (1 : (ZMod p)ˣ) else Units.mk0 _ h
  have lift : ∀ a ∈ bases, (b a : ZMod p) = (a : ZMod p) := by
    intro a ha
    have nz : (a : ZMod p) ≠ 0 := (IsUnit.of_pow_eq_one (killed a ha) pos.ne').ne_zero
    simp [b,nz]
  refine exponent_bound hp width pos b lift (fun a ha => Units.ext ?_)
  rw [Units.val_pow_eq_pow_val,lift a ha,killed a ha,Units.val_one]

/-- The witness may depend on D. This statement does not assert that a
single base has order larger than the threshold. -/
theorem exists_witness {p D : ℕ} (hp : p.Prime) (width : 2^1023 ≤ p) (pos : 0 < D)
    (small : D ≤ 2^310) : ∃ a ∈ bases, (a : ZMod p)^D ≠ 1 := by
  by_contra! h
  exact (not_lt_of_ge small) (exponent_bound_of_pow hp width pos h)

end PrimeFactors.TiltedPrimes
