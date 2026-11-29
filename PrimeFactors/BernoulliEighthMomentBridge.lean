import PrimeFactors.QuadraticMomentPolynomial
import PrimeFactors.NegativeEightSeventhBit

/-! # The degree-nine Bernoulli polynomial and the seventh bit of the even-order sequence

The general Bernoulli reading at order eight equals the explicit degree-nine
integer moment. At order zero the first moment suffices for a zero-mass
period. These are finite rational identities. -/

namespace PrimeFactors.BernoulliEighthMomentBridge

open Finset PeriodicEulerDerivative PeriodicMomentRows PeriodicMomentCongruence
open NegativeEightMoments NegativeEightTamePair QuadraticMomentPolynomial
open private PrimeFactors.NegativeEightTamePair.anti_twist
  PrimeFactors.NegativeEightTamePair.anti4 PrimeFactors.NegativeEightTamePair.anti8 from
  PrimeFactors.NegativeEightTamePair

private theorem eval_one (x : ℚ) : (Polynomial.bernoulli 1).eval x = x-1/2 := by
  norm_num [Polynomial.bernoulli, sum_range_succ, Polynomial.eval_monomial]
  ring

private theorem eval_nine (x : ℚ) : (Polynomial.bernoulli 9).eval x =
    x^9-9/2*x^8+6*x^7-21/5*x^5+2*x^3-3/10*x := by
  have b5 := bernoulli'_odd_eq_zero (n:=5) (by decide) (by decide)
  have b6 : bernoulli' 6=1/42 := by
    rw [bernoulli'_def]
    norm_num [sum_range_succ,Nat.choose,b5]
  have b7 := bernoulli'_odd_eq_zero (n:=7) (by decide) (by decide)
  have b8 : bernoulli' 8= -1/30 := by
    rw [bernoulli'_def]
    norm_num [sum_range_succ,Nat.choose,b5,b6,b7]
  have b9 := bernoulli'_odd_eq_zero (n:=9) (by decide) (by decide)
  norm_num [Polynomial.bernoulli, sum_range_succ, Polynomial.eval_monomial,
    bernoulli,Nat.choose,b5,b6,b7,b8,b9]
  ring

/-- The complete first moment gives the order-zero reading for a zero-mass period. -/
theorem reading_zero {d : ℕ} (_pos : 0<d) (χ : ℕ → ℤ) (zero : ∑ a∈range d,χ a=0) :
    reading d χ 0 = -(first d χ:ℚ)/d := by
  have mass : ∑ a∈range d,(χ a:ℚ)=0 := by exact_mod_cast zero
  unfold reading bernoulliValue first
  simp only [zero_add,Nat.cast_zero,pow_zero,one_mul,zero_add,div_one,eval_one,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast,mul_sub,sum_sub_distrib,←sum_mul,mass,zero_mul,sub_zero]
  simp_rw [←mul_div_assoc]
  rw [←sum_div,neg_div]

/-- The explicit integer numerator at minus eight is the general finite Bernoulli reading. -/
theorem reading_eight {d : ℕ} (pos : 0<d) (χ : ℕ → ℤ) :
    reading d χ 8 = value d χ := by
  have nz : (d:ℚ)≠0 := by exact_mod_cast pos.ne'
  unfold reading bernoulliValue value moment
  simp only [show 8+1=9 by decide, eval_nine, Int.cast_sum, Int.cast_mul]
  simp only [mul_sum, ←sum_neg_distrib, sum_div]
  apply sum_congr rfl
  intro a _
  unfold power9
  push_cast
  field_simp
  ring

/-- Both general even-order sequences have the same digit in their index-four gap. -/
theorem native_gap_bit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1) :
    let N := p*q
    let e := NegativeEightSeventhBit.residueBit p
    let F := values 4 N c4
    let G := values 8 N c8
    F 4-F 0-64*(e:ℚ) ∈ multiples 7 ∧ G 4-G 0-64*(e:ℚ) ∈ multiples 7 := by
  have old := NegativeEightSeventhBit.native_gap_bit pp qp ne po qo one
  obtain ⟨_,z4⟩ := PrimeFactors.NegativeEightTamePair.anti_twist (PrimeFactors.NegativeEightTamePair.anti4 one)
  obtain ⟨_,z8⟩ := PrimeFactors.NegativeEightTamePair.anti_twist (PrimeFactors.NegativeEightTamePair.anti8 one)
  have pos := Nat.mul_pos pp.pos qp.pos
  rw [show 2*(2*(p*q))=4*(p*q) by ring] at z4
  rw [show 2*(4*(p*q))=8*(p*q) by ring] at z8
  dsimp only [values,show 2*4=8 by decide,Nat.mul_zero]
  rw [reading_eight (by positivity),reading_eight (by positivity),
      reading_zero (by positivity) _ z4,reading_zero (by positivity) _ z8]
  simpa [multiples,Delta,gap,neg_div] using old

end PrimeFactors.BernoulliEighthMomentBridge
