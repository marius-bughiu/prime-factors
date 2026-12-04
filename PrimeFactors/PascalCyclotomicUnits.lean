import PrimeFactors.PascalLucasBlockProduct
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.ZMod.Basic

/-! Geometric blocks are invertible modulo a prime cyclotomic polynomial
over every commutative ring, including rings of the same characteristic. -/
namespace PrimeFactors.PascalCyclotomicUnits

open Finset Polynomial PascalLucasBlockProduct

private theorem split_sum {R : Type*} [CommSemiring R] (a b : ℕ) (x : R) :
    G (a+b) x = G a x + x^a * G b x := by
  simp only [G, sum_range_add, pow_add, mul_sum]

/-- Splitting a geometric sum into constant-length blocks uses no division. -/
theorem blocks {R : Type*} [CommSemiring R] (a b : ℕ) (x : R) :
    G a x * G b (x^a) = G (a*b) x := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
    have last : G (b+1) (x^a) = G b (x^a)+(x^a)^b := sum_range_succ _ b
    rw [last, mul_add, ih, Nat.mul_succ, split_sum, ← pow_mul, mul_comm (G a x)]

/-- A Bézout identity for geometric sums at any ring element. The two
integer lengths need only be relatively prime. -/
theorem coprime_lengths {R : Type*} [CommRing R] {a q : ℕ} (hq : 1 < q)
    (cop : a.Coprime q) (x : R) : IsCoprime (G a x) (G q x) := by
  let u := ((a : ZMod q)⁻¹).val
  have inv : a*u % q = 1 % q := (ZMod.natCast_eq_natCast_iff' ..).mp (by
    simpa only [Nat.cast_mul, Nat.cast_one, u] using ZMod.mul_val_inv cop)
  let k := (a*u)/q
  have rep : a*u = 1+q*k := by
    have h := Nat.mod_add_div (a*u) q
    rw [inv, Nat.mod_eq_of_lt hq] at h
    exact h.symm
  have eq := blocks a u x
  have one : G 1 x = 1 := by simp [G]
  rw [rep, split_sum, ← blocks q k x, one, pow_one] at eq
  refine ⟨G u (x^a), -(x*G k (x^q)), ?_⟩
  linear_combination eq

/-- If neither exponent nor block length is divisible by q, the expanded
block is a unit modulo Φ_q in R[X]. There is no restriction on characteristic. -/
theorem block (R : Type*) [CommRing R] {q m t : ℕ} (hq : q.Prime)
    (hm : ¬q ∣ m) (ht : ¬q ∣ t) :
    IsCoprime (G m ((X : R[X])^t)) (cyclotomic q R) := by
  letI : Fact q.Prime := ⟨hq⟩
  have unit := coprime_lengths hq.one_lt
    (hq.coprime_iff_not_dvd.mpr (fun h => (hq.dvd_mul.mp h).elim ht hm)).symm (X : R[X])
  rw [← blocks t m] at unit
  simpa only [cyclotomic_prime, G] using unit.of_mul_left_right

end PrimeFactors.PascalCyclotomicUnits
