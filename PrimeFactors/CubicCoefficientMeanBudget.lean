import PrimeFactors.UniformLucasNormPopulation

/-! A mean budget for two-coefficient cubic counts at the smaller prime.
The only quadratic term is the square of the unsigned common neighbor gcd. -/
namespace PrimeFactors.CubicCoefficientMeanBudget

open Finset MixedPrefixSample UniformLucasNormCount
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

noncomputable def mean (rate : ℕ×ℕ→ℚ) : ℚ := (∑ z∈eligible, rate z)/eligible.card

/-- Sufficient local estimate, including up to one additional singular row
per field element. A chosen eligible pair contributes its own conditional
probability before averaging over the prime pairs. -/
theorem budget (rate : ℕ×ℕ→ℚ)
    (localBound : ∀z∈eligible, 6*(X:ℚ)^2*rate z ≤
      (((z.1-1).gcd (z.2-1):ℕ):ℚ)^2 + 42*(X:ℚ)) :
    mean rate<1/(2:ℚ)^999 := by
  let k (z : ℕ×ℕ):=(common z.1 z.2 (true,true)-1)/2
  have mass : (∑ z∈eligible,(k z:ℚ)^2)≤(X:ℚ)^3:= by
    exact_mod_cast UniformLucasNormPopulation.sign_mass (true,true)
  have every (z : ℕ×ℕ) (hz : z∈eligible) :
      6*(X:ℚ)^2*rate z≤4*(k z:ℚ)^2+50*(X:ℚ) := by
    let g:=(z.1-1).gcd (z.2-1)
    have h : k z=(g-1)/2:=by simp [k,g,common,neighbor,shift]
    obtain ⟨p,_,_⟩:=eligible_props hz
    obtain ⟨_,upper,prime⟩:=prime_props p
    have cap : g≤2*X:= (Nat.gcd_le_left _ (Nat.sub_pos_of_lt prime.one_lt)).trans upper
    have gd : g≤2*(k z)+2:=by omega
    have gm : g^2 ≤ 4*(k z)^2+4*g := by
      by_cases zero : g=0
      · simp [zero]
      · have d : 2*(k z)+1≤g:=by omega
        nlinarith only [Nat.pow_le_pow_left gd 2,d]
    have gm' : (g:ℚ)^2≤4*(k z:ℚ)^2+4*(g:ℚ):=by exact_mod_cast gm
    have cap' : (g:ℚ)≤2*(X:ℚ):=by exact_mod_cast cap
    have loc:=localBound z hz
    change 6*(X:ℚ)^2*rate z≤(g:ℚ)^2+42*(X:ℚ) at loc
    linarith
  have sum:=sum_le_sum every
  rw [←mul_sum,sum_add_distrib,←mul_sum] at sum
  simp only [sum_const,nsmul_eq_mul] at sum
  have pop : (X:ℚ)^2<21000000*(eligible.card:ℚ):=by
    exact_mod_cast (show X^2<21000000*eligible.card by
      rw [show X^2=2^2046 by decide +kernel];exact ChebyshevPrimeSample.eligible_count)
  have xp : 0<(X:ℚ):=by exact_mod_cast (by decide +kernel : 0<X)
  have ep : 0<(eligible.card:ℚ):=by nlinarith
  have charge : 6*(X:ℚ)*(∑z∈eligible,rate z)<84000050*(eligible.card:ℚ):=by
    apply lt_of_mul_lt_mul_left (a:=(X:ℚ)) _ xp.le
    nlinarith only [sum,mass,mul_lt_mul_of_pos_left pop xp]
  have num : (2:ℚ)^999*84000050≤6*(X:ℚ):=by exact_mod_cast (by decide +kernel : 2^999*84000050≤6*X)
  rw [mean,div_lt_div_iff₀ ep (by positivity),one_mul]
  apply lt_of_mul_lt_mul_left (a:=6*(X:ℚ)) _ (by positivity)
  nlinarith only [mul_lt_mul_of_pos_left charge (by positivity : 0<(2:ℚ)^999),
    mul_le_mul_of_nonneg_right num ep.le]

end PrimeFactors.CubicCoefficientMeanBudget
