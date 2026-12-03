import PrimeFactors.OddGridFirstThirdPopulation

/-! Two prime observation widths on the same population. The bounds allow
arbitrary dependence between their ambiguity events. -/
namespace PrimeFactors.PairedGridWordPopulation

open Finset MixedPrefixSample OddGridFirstThirdPopulation NormalizedRowExceptionBudget
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible hits

/-- The selected second observation width. -/
def width : ℕ := 2^521-1

theorem width_prime : width.Prime := by
  apply lucas_lehmer_sufficiency 521 (by decide)
  norm_num

instance : Fact width.Prime := ⟨width_prime⟩

attribute [local instance] OddGridFirstThirdPopulation.instFactPrimeModulus

theorem at_521 : 2^469*(hits (@ambiguous width _)).card<eligible.card := by
  apply shape_fraction (H:=(X+2*width-1)/(2*width)) <;> decide +kernel

private theorem weighted_sum {a b d : ℕ} (u v t : ℕ) (tp : 0<t) (eq : v=t*u)
    (ha : u*a<d) (hb : v*b<d) : v*(a+b)<(t+1)*d := by
  have first : v*a<t*d := by rw [eq,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ha tp
  rw [Nat.mul_add,Nat.add_mul,one_mul]
  exact Nat.add_lt_add first hb

/-- Even counting the intersection twice, the fraction having an ambiguity at
either width is strictly below 2⁻⁴⁵⁸ + 2⁻⁴⁶⁹. -/
theorem summed :
    2^469*((hits (@ambiguous SumResiduePrimePairs.modulus _)).card+(hits (@ambiguous width _)).card)<
      (2^11+1)*eligible.card := by
  exact weighted_sum (2^458) (2^469) (2^11) (by decide) (by decide +kernel) at_511 at_521

theorem either_width :
    2^469*((hits (@ambiguous SumResiduePrimePairs.modulus _))∪(hits (@ambiguous width _))).card<
      (2^11+1)*eligible.card := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_union_le ..)) summed

end PrimeFactors.PairedGridWordPopulation
