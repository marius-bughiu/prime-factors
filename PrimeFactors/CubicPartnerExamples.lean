import PrimeFactors.CubicPartnerReadings
import PrimeFactors.CubicRootPermutation

/-! Local-to-global examples for the two central readings of a cubic.
The tests use only the product and signed integer coefficients. -/
namespace PrimeFactors.CubicPartnerExamples

open CubicPartnerReadings CubicRootPermutation

/-- Both public recurrences correspond to the ordinary and inverse power
sums in every splitting field of the reduced cubic. -/
theorem inverse_moment {K : Type*} [Field K] (x y z : K) (r s : ℤ)
    (tr : (r:K)=x+y+z) (pair : (s:K)=x*y+x*z+y*z) (norm : x*y*z=1) (j : ℕ) :
    (moment s r j:K)=x⁻¹^j+y⁻¹^j+z⁻¹^j := by
  have hx : x⁻¹=y*z:=inv_eq_of_mul_eq_one_right (by linear_combination norm)
  have hy : y⁻¹=x*z:=inv_eq_of_mul_eq_one_right (by linear_combination norm)
  have hz : z⁻¹=x*y:=inv_eq_of_mul_eq_one_right (by linear_combination norm)
  apply from_roots
  · rw [hx,hy,hz,pair];ring
  · rw [hx,hy,hz,tr]
    linear_combination -(x+y+z)*norm
  · rw [hx,hy,hz]
    linear_combination (x*y*z+1)*norm

theorem two_readings_iff {K : Type*} [Field K] (x y z : K) (r s : ℤ)
    (tr : (r:K)=x+y+z) (pair : (s:K)=x*y+x*z+y*z) (norm : x*y*z=1) (j : ℕ) :
    ((moment r s j:K)=(r:K) ∧ (moment s r j:K)=(s:K)) ↔
      roots (x^j) (y^j) (z^j)=roots x y z := by
  have one : x^j*y^j*z^j=1 := by rw [←mul_pow,←mul_pow,norm,one_pow]
  have first:=from_roots x y z r s tr pair norm j
  have second:=inverse_moment x y z r s tr pair norm j
  have base : (s:K)=x⁻¹+y⁻¹+z⁻¹ := by
    simpa [moment,terms] using inverse_moment x y z r s tr pair norm 1
  rw [first,second,tr,base,inv_pow,inv_pow,inv_pow]
  exact coefficients_iff norm one

private theorem residue (r s t : ℤ) {p q : ℕ} (pPrime : p.Prime) (qPrime : q.Prime)
    (ne : p≠q) (atP : moment r s q ≡ t [ZMOD p]) (atQ : moment r s p ≡ t [ZMOD q]) :
    moment r s (p*q) ≡ t [ZMOD (p*q:ℕ)] := by
  have cop:= (Nat.coprime_primes pPrime qPrime).mpr ne
  push_cast
  apply Int.modEq_and_modEq_iff_modEq_mul (by simpa using cop) |>.mp
  constructor
  · exact (by simpa only [Nat.mul_one] using local_index r s pPrime q 1 : moment r s (p*q) ≡ moment r s q [ZMOD p]).trans atP
  · rw [Nat.mul_comm]
    exact (by simpa only [Nat.mul_one] using local_index r s qPrime p 1 : moment r s (q*p) ≡ moment r s p [ZMOD q]).trans atQ

/-- The selected cubic's two readings single out opposite primes. -/
theorem opposite :
    moment (-4) 3 11663 ≡ 2243 [ZMOD 11663] ∧
    moment 3 (-4) 11663 ≡ 10903 [ZMOD 11663] ∧
    Nat.gcd (2243+4) 11663=107 ∧ Nat.gcd (10903-3) 11663=109 := by
  refine ⟨?_,?_,by decide,by decide⟩ <;>
    apply residue (p:=107) (q:=109) <;> decide +kernel

/-- For X³−X−1, switching to the reciprocal reading can either
lose a proper divisor or supply one missed by the ordinary trace. -/
theorem perrin :
    moment 0 (-1) 2183 ≡ 259 [ZMOD 2183] ∧ moment (-1) 0 2183 ≡ 1606 [ZMOD 2183] ∧
    Nat.gcd 259 2183=37 ∧ Nat.gcd (1606+1) 2183=1 ∧
    moment 0 (-1) 551 ≡ 383 [ZMOD 551] ∧ moment (-1) 0 551 ≡ 531 [ZMOD 551] ∧
    Nat.gcd 383 551=1 ∧ Nat.gcd (531+1) 551=19 := by
  refine ⟨?_,?_,by decide,by decide,?_,?_,by decide,by decide⟩
  · apply residue (p:=37) (q:=59) <;> decide +kernel
  · apply residue (p:=37) (q:=59) <;> decide +kernel
  · apply residue (p:=19) (q:=29) <;> decide +kernel
  · apply residue (p:=19) (q:=29) <;> decide +kernel

end PrimeFactors.CubicPartnerExamples
