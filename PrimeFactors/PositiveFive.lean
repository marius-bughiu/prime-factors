import PrimeFactors.SquareClassProjection
import PrimeFactors.HalfMassFive

/-! A public square root of five selects one of the two complementary
parts of the factor-sum sieve at every power of five. -/

namespace PrimeFactors.PositiveFive

open Finset HalfMassFive
open scoped Classical
open private PrimeFactors.HalfMassFive.support_count PrimeFactors.HalfMassFive.regular_count
  PrimeFactors.HalfMassFive.regular_sub from PrimeFactors.HalfMassFive

/-- A positive norm of five supplies the additional information using N alone. -/
theorem norm_square {N A : ℕ} (h : A^2 = 4*N+5) : IsSquare (5 : ZMod N) := by
  refine ⟨(A : ZMod N), ?_⟩
  have cast := congrArg (fun x : ℕ => (x : ZMod N)) h
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_self, mul_zero, zero_add, pow_two] using cast.symm

/-- Reciprocity forces each odd divisor to be 1 or −1 modulo five. -/
theorem divisor_digit {N d : ℕ} (odd : Odd d) (dv : d ∣ N)
    (cop : Nat.Coprime 5 N) (sq : IsSquare (5 : ZMod N)) :
    (d : ZMod 5)^2 = 1 := by
  have symbol := SquareClassProjection.positive_divisor (D:=5) (by decide) odd dv cop
    (by simpa using sq)
  have reduced : jacobiSym ((d%5 : ℕ) : ℤ) 5 = 1 := by
    simpa only [Int.natCast_mod, ←jacobiSym.mod_left] using symbol
  have check (r : ℕ) (small : r < 5) (sign : jacobiSym (r : ℤ) 5 = 1) :
      (r : ZMod 5)^2 = 1 := by
    interval_cases r <;> norm_num at *
    decide
  rw [← ZMod.natCast_mod d 5]
  exact check _ (Nat.mod_lt d (by decide)) reduced

/-- In the first branch both factor digits coincide. In the second
branch they are opposite. The second branch is used only at product four. -/
noncomputable def retained (n k : ℕ) : Finset (RingAt k) :=
  if (n : ZMod 5) = 1 then singular n k
  else univ.filter fun s => firstPrimeDigit 5 (k+1) s = 0

/-- The selected sums capture exactly the local factor pairs with positive
sign at five, even when the precision exponent is even. -/
theorem retained_iff {n k : ℕ} (digit : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4)
    {x y : RingAt k} (pair : x*y = (n : RingAt k)) :
    x+y ∈ retained n k ↔ (firstPrimeDigit 5 (k+1) x)^2 = 1 := by
  let f := firstPrimeDigit 5 (k+1)
  have prod : f x * f y = (n : ZMod 5) := by
    simpa only [map_mul,map_natCast] using congrArg f pair
  have feasible : AdmissibleSum (n : RingAt k) (x+y) := ⟨x,y,pair,rfl⟩
  rcases digit with one | four
  · have unit : ¬5 ∣ n := (ZMod.natCast_zmod_eq_zero_iff_dvd n 5).mpr.mt
      (by rw [one]; decide)
    have sq : IsSquare (n : ZMod 5) := by rw [one]; exact ⟨1,by simp⟩
    rw [retained, if_pos one, mem_singular_iff unit sq, and_iff_right feasible]
    simp only [map_sub,map_pow,map_mul,map_add,map_natCast,map_ofNat,one]
    have rule : ∀ a b : ZMod 5, a*b=1 → ((a+b)^2-4*1=0 ↔ a^2=1) := by decide +kernel
    exact rule (f x) (f y) (prod.trans one)
  · have ne : (n : ZMod 5) ≠ 1 := by rw [four]; decide
    rw [retained, if_neg ne, mem_filter, and_iff_right (mem_univ _), map_add]
    have rule : ∀ a b : ZMod 5, a*b=4 → (a+b=0 ↔ a^2=1) := by decide +kernel
    exact rule (f x) (f y) (prod.trans four)

/-- Both possible public digits and the selected remainder of the true sum. -/
theorem covers {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (cop : Nat.Coprime 5 (p*q)) (sq : IsSquare (5 : ZMod (p*q))) (k : ℕ) :
    (((p*q : ℕ) : ZMod 5) = 1 ∨ ((p*q : ℕ) : ZMod 5) = 4) ∧
    ((p+q : ℕ) : RingAt k) ∈ retained (p*q) k := by
  have dp := divisor_digit hp (dvd_mul_right p q) cop sq
  have dq := divisor_digit hq (dvd_mul_left q p) cop sq
  have rule : ∀ a b : ZMod 5, a^2=1 → b^2=1 → (a*b=1 ∨ a*b=4) := by decide +kernel
  have digit : ((p*q : ℕ) : ZMod 5) = 1 ∨ ((p*q : ℕ) : ZMod 5) = 4 := by
    rw [Nat.cast_mul]
    exact rule _ _ dp dq
  refine ⟨digit, ?_⟩
  rw [Nat.cast_add, retained_iff digit (Nat.cast_mul p q).symm, map_natCast]
  exact dp

/-- Both branches, with the full price of the ordinary local sum table. -/
theorem counts {n : ℕ} (digit : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4) (k : ℕ) :
    retained n k ⊆ support n k ∧
    (support n k).card = 5^(k+1) + 2*primePowerSquareCount 5 k ∧
    (retained n k).card =
      if (n : ZMod 5) = 1 then 2*primePowerSquareCount 5 k else 5^(k+1) := by
  have unit : ¬5 ∣ n := (ZMod.natCast_zmod_eq_zero_iff_dvd n 5).mpr.mt (by
    rcases digit with h|h <;> rw [h] <;> decide)
  have sq : IsSquare (n : ZMod 5) := by
    rcases digit with h|h
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨2,by rw [h]; decide⟩
  refine ⟨?_, PrimeFactors.HalfMassFive.support_count unit sq k, ?_⟩
  · unfold retained
    split
    · exact sdiff_subset
    · exact PrimeFactors.HalfMassFive.regular_sub unit sq
  · unfold retained
    split
    · exact (attained unit sq k).1
    · exact PrimeFactors.HalfMassFive.regular_count k

theorem counts625 {n : ℕ} (digit : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4) :
    (support n 2).card = 147 ∧
    (retained n 2).card = if (n : ZMod 5) = 1 then 22 else 125 :=
  (counts digit 2).2

end PrimeFactors.PositiveFive
