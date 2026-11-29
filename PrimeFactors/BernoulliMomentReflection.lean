import PrimeFactors.PeriodicMomentRows
import PrimeFactors.NegativeEightSquareReading
import PrimeFactors.NegativeEightTamePair

/-! # Reflection of Bernoulli polynomials and the missing odd readings

An odd character has zero finite Bernoulli reading at every negative odd
integer. The proof uses only polynomial differentiation and reversal
of the order of a finite sum. -/

namespace PrimeFactors.BernoulliMomentReflection

open Finset Polynomial PeriodicMomentRows PeriodicEulerDerivative
open scoped Polynomial

/-- The reflection identity as a polynomial equality over the rationals. -/
theorem polynomial (n : ℕ) :
    (Polynomial.bernoulli n).comp (1-X) = C ((-1:ℚ)^n) * Polynomial.bernoulli n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P : ℚ[X] := (Polynomial.bernoulli (n+1)).comp (1-X) -
      C ((-1:ℚ)^(n+1)) * Polynomial.bernoulli (n+1)
    have deriv : derivative P=0 := by
      unfold P
      rw [map_sub,derivative_comp,derivative_C_mul,derivative_bernoulli_add_one]
      simp only [map_sub,derivative_one,derivative_X,mul_comp,add_comp,natCast_comp,one_comp,ih,
        pow_succ,map_mul,map_neg,map_one]
      ring
    have ev : P.eval 0=0 := by
      simp only [P,eval_sub,eval_comp,eval_one,eval_X,sub_zero,eval_mul,eval_C,
        bernoulli_eval_one,bernoulli_eval_zero,bernoulli'_eq_bernoulli]
      ring
    have constant := eq_C_of_derivative_eq_zero deriv
    have cp : P=0 := constant.trans (by rw [coeff_zero_eq_eval_zero,ev,map_zero])
    exact sub_eq_zero.mp cp

theorem eval_reflection (n : ℕ) (x : ℚ) :
    (Polynomial.bernoulli n).eval (1-x)=(-1:ℚ)^n*(Polynomial.bernoulli n).eval x := by
  simpa only [eval_comp,eval_sub,eval_one,eval_X,eval_mul,eval_C] using
    congrArg (Polynomial.eval x) (polynomial n)

private theorem odd_sum {d : ℕ} (dp : 0<d) (f : ℕ → ℚ) (z : f 0=0)
    (neg : ∀ a, 0<a → a<d → f (d-a)= -f a) : ∑ a∈range d,f a=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  rw [sum_range_succ',z,add_zero]
  have rev := sum_range_reflect (fun a => f (a+1)) k
  have opposite : (∑ a∈range k,f (k-1-a+1)) = -(∑ a∈range k,f (a+1)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    have h := mem_range.mp ha
    rw [show k-1-a+1=k+1-(a+1) by omega,neg (a+1) (by omega) (by omega)]
  linarith only [rev,opposite]

/-- Every negative odd order gives zero for an odd periodic weight vanishing
at the zero representative. The modulus and the order are arbitrary. -/
theorem negative_odd {d : ℕ} (dp : 0<d) (χ : ℕ → ℤ) (z : χ 0=0)
    (antisym : ∀ a, a≤d → χ (d-a)= -χ a) (v : ℕ) : reading d χ (2*v+1)=0 := by
  let B := Polynomial.bernoulli (2*v+1+1)
  have sign : (-1:ℚ)^(2*v+1+1)=1 := by
    rw [show 2*v+1+1=2*(v+1) by omega,pow_mul]
    norm_num
  have sum := odd_sum dp (fun a => (χ a:ℚ)*B.eval ((a:ℚ)/d)) (by simp [z]) (by
    intro a pos lt
    have dn : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
    have frac : (((d-a:ℕ):ℚ)/d)=1-(a:ℚ)/d := by rw [Nat.cast_sub lt.le]; field_simp
    dsimp only
    rw [antisym a lt.le,frac]
    change ((-χ a:ℤ):ℚ)* (Polynomial.bernoulli _).eval (1-_)=_
    rw [eval_reflection,sign,one_mul,Int.cast_neg,neg_mul])
  dsimp only [B] at sum
  unfold reading bernoulliValue
  rw [sum,mul_zero,neg_zero,zero_div]

open NegativeEightTamePair
open private PrimeFactors.NegativeEightSquareReading.reflection
  PrimeFactors.NegativeEightSquareReading.vanishes from PrimeFactors.NegativeEightSquareReading

/-- Both original quadratic twists have zero reading at every negative odd
order. No primitivity or analytic special-value premise is used. -/
theorem native {N : ℕ} (one : N%8=1) (v : ℕ) :
    reading (4*N) (twist N c4) (2*v+1)=0 ∧ reading (8*N) (twist N c8) (2*v+1)=0 := by
  have np : 0<N := by omega
  constructor
  · exact negative_odd (Nat.mul_pos (by decide) np) _
      (PrimeFactors.NegativeEightSquareReading.vanishes N false 0 (by decide))
      (PrimeFactors.NegativeEightSquareReading.reflection one false) v
  · exact negative_odd (Nat.mul_pos (by decide) np) _
      (PrimeFactors.NegativeEightSquareReading.vanishes N true 0 (by decide))
      (PrimeFactors.NegativeEightSquareReading.reflection one true) v

end PrimeFactors.BernoulliMomentReflection
