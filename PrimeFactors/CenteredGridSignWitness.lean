import PrimeFactors.CenteredGridPrimeExamples
import PrimeFactors.CenteredJacobiIncrements
import PrimeFactors.OffsetGridSignFrequency

/-! # Two chosen 2,048-bit products with matching centered observations

The compared data include all width-64 Jacobi-prefix parities, the enormous
parity neighborhoods of the interior points, and the exact signed Jacobi
terms at distances at most four from each grid point. -/

namespace PrimeFactors.CenteredGridSignWitness

open CenteredGridPrimeExamples CenteredJacobiIncrements PrefixSignPrimeFrequency
open JointDyadicPrimeFrequency

set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
attribute [local irreducible] population

abbrev leftProduct := first*second
abbrev rightProduct := mirrorFirst*mirrorSecond

theorem public_data : leftProduct%256=89 ∧ rightProduct%256=89 ∧
    (first+second)%256=138 ∧ (mirrorFirst+mirrorSecond)%256=118 ∧
    positive first second=true ∧ positive mirrorFirst mirrorSecond=false := by decide +kernel

theorem same_grid : measured leftProduct = measured rightProduct := by
  refine Prod.ext (by decide +kernel) (funext fun j => ?_)
  exact FiniteRationalPrefixAmbiguity.reflected_profile (d:=64)
    first_prime second_prime (by decide +kernel)
    mirrorFirst_prime mirrorSecond_prime (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j

/-- Every parity in every interior window of radius 2^1017 agrees. -/
theorem same_neighborhoods :
    OffsetGridSignFrequency.observe leftProduct = OffsetGridSignFrequency.observe rightProduct := by
  have a : (first,second) ∈ population eligible := mem_sample.mpr
    ⟨first_prime,second_prime,by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel⟩
  have b : (mirrorFirst,mirrorSecond) ∈ population eligible := mem_sample.mpr
    ⟨mirrorFirst_prime,mirrorSecond_prime,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (OffsetGridSignFrequency.observe_eq a).trans
    ((congrArg OffsetGridSignFrequency.expand same_grid).trans (OffsetGridSignFrequency.observe_eq b).symm)

/-- The two products also have the same exact Jacobi symbols throughout the
bounded window, even though negative and positive symbols both occur. -/
theorem signed_increments (j : ℕ) (t : ℤ) (small : t.natAbs ≤ 4) :
    increment leftProduct j t = increment rightProduct j t := by
  exact periodic (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) j t small

theorem nonconstant :
    (measured leftProduct).2 2=1 ∧ increment leftProduct 1 0=1 ∧
    increment leftProduct 13 0= -1 := by
  constructor
  · exact (FiniteRationalPrefixAmbiguity.raw_four_floors first_prime second_prime
      (by decide +kernel) 2 64).trans (by decide +kernel)
  · have at_odd_gap (j m : ℕ) (g : (gap leftProduct j 0).natAbs=m) (odd : Odd m) :
        increment leftProduct j 0 = jacobiSym ((leftProduct%m:ℕ):ℤ) m := by
      rw [at_gap (by decide +kernel : leftProduct%8=1),g,
        jacobiSym.quadratic_reciprocity_one_mod_four' odd (by decide +kernel : leftProduct%4=1),
        jacobiSym.mod_left,Int.natCast_mod]
    constructor
    · rw [at_odd_gap 1 25 (by decide +kernel) (by decide),show leftProduct%25=7 by decide +kernel]
      norm_num
    · rw [at_odd_gap 13 5 (by decide +kernel) (by decide),show leftProduct%5=2 by decide +kernel]
      norm_num

end PrimeFactors.CenteredGridSignWitness
