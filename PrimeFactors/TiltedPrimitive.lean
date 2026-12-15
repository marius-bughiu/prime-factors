import PrimeFactors.TiltedSliceMass
import PrimeFactors.TiltedParity
import PrimeFactors.TiltedPrimitiveImages

namespace PrimeFactors.TiltedPrimitive
open Finset TiltedSliceMass

/-- In a prefix of positive integers, an odd entry receives weight four
and an even one receives weight two. The excess over three per entry is
either zero or one, regardless of the positions of the slice boundaries. -/
theorem alternating (n : ℕ) :
    (∑ x ∈ range n, (if x % 2 = 0 then (4:ℤ) else 2)) =
      3*(n:ℤ) + (n%2:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split <;> omega

/-- The extra unit goes only to the initial width. The assumed prefix
count n at a cut is the number of positive x for which b D x ≤ k K. -/
theorem area (X : ℕ → ℤ) (b : ℕ) (D K : ℤ)
    (bp : 0 < b) (dp : 0 < D)
    (cuts : ∀ k ≤ b, ∃ n : ℕ, b*D*n ≤ k*K ∧
      (∑ i ∈ range k, X i) = 3*(n:ℤ) + (n%2:ℕ)) :
    b*D*(∑ i ∈ range b, X i*span b i) ≤
      3*K*(∑ i ∈ range b, span b i) + b*D*span b 0 := by
  let g (i : ℕ) := 3*K + if i=0 then (b:ℤ)*D else 0
  have prefixCount : ∀ k ≤ b, ∑ i ∈ range k, b*D*X i ≤ ∑ i ∈ range k, g i := by
    intro k kb
    by_cases zero : k = 0
    · simp [zero]
    have kp : 0 < k := by omega
    obtain ⟨n,cut,h⟩ := cuts k kb
    rw [← mul_sum, h]
    simp only [g, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_ite_eq', mem_range, kp, if_true]
    have rem := mul_le_mul_of_nonneg_left (show ((n%2:ℕ):ℤ) ≤ 1 by omega)
      (show 0 ≤ (b:ℤ)*D by positivity)
    linarith
  have h := weighted (fun i => (b:ℤ)*D*X i) g (span b) b prefixCount
    (by intro i _; unfold span; omega) (by unfold span; omega)
  simpa only [g, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_range, bp, if_true, mul_assoc, ← mul_sum] using h

/-- Swapping the two assigned divisors preserves the multiplier of
each content term. Sum both orientations before bounding the endpoint. -/
theorem symmetric (K E u v : ℚ) :
    (K*u + E*v) + (K*v + E*u) = (K+E)*u + (K+E)*v := by ring

/-- Upper bound on the number of placements at a failed prime.
This two-term majorant lets the divisor expansion charge the cases
where one residual coefficient is zero separately. -/
theorem expand {p : ℕ} (odd : Odd p) (u v : ℤ)
    (prime : Prime (p:ℤ)) :
    TiltedPrimitiveImages.cap u v p ≤ (p-1)/2 +
      ((p-1)/2)*((if (p:ℤ) ∣ u then 1 else 0) + (if (p:ℤ) ∣ v then 1 else 0)) := by
  obtain ⟨k,h⟩ := odd
  unfold TiltedPrimitiveImages.cap
  by_cases hu : (p:ℤ) ∣ u <;> by_cases hv : (p:ℤ) ∣ v <;>
    simp [prime.dvd_mul, hu, hv] <;> omega

open TiltedPrefix
set_option exponentiation.threshold 4096

/-- All three area calculations use the same search. We take the least
valid bound separately at each failure threshold before grouping. -/
noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(4, 296065, 6488092489237, 1),
   (5, 811568, 152579056082, 5),
   (6, 2304994, 12565372152, 32),
   (7, 5501295, 864633233, 185),
   (8, 11258774, 53534950, 1058),
   (9, 20063505, 2811781, 6192),
   (10, 31507830, 142717, 34820),
   (11, 44024493, 10802, 169454),
   (12, 55161142, 2822, 508361),
   (14, 126396293, 1777, 847269),
   (17, 151473063, 968, 1016722),
   (21, 67633577, 243, 1270903),
   (27, 6863832, 15, 1694537),
   (36, 26519, 1, 2541805),
   (56, 1, 1, 5083610)]
  -- END GROUPS

theorem price :
    validAt duration 0 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 24812082011181618770068431722299009157606169725405497316631913129607128163063754427403802666195714240938542592107804098560 ∧
    114*(chargeAt duration 0 plan * 2^360) < 10*previous ∧
    20*chargeAt duration 0 plan < 19*chargeAt duration 0 TiltedSliceMass.plan := by
  decide +kernel

/-- The selected row has both an even first weight and a failed prime
at which the unrestricted map has fixed points. -/
theorem control :
    50500057*51600037 = 2605804809702109 ∧
    50500057 % 385 = 377 ∧ 2605804809702109 % 11 = 4 ∧
    66*(50500057+51600037) = 5746091604+24*385^2*279 ∧
    (66+66*2605804809702109) % 24 = 12 ∧
    66+12*385 = 71*66 ∧ (71*2605804809702109) % 385 = 377^2 % 385 ∧
    ((List.range 11).filter (fun j => j^2 % 11 == 4)) = [2,9] := by
  decide +kernel

end PrimeFactors.TiltedPrimitive
