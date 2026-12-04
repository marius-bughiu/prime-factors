import PrimeFactors.PascalFiveFixedChoice
import PrimeFactors.PascalFiveChoiceAggregation
import PrimeFactors.PascalReadingScoreTable
import PrimeFactors.PascalMenuPrimePopulation

/-! Exact success rate for selecting one of five small observation primes
using only the public product class. The prime-box comparison takes two
explicit prime-count estimates for each relevant residue class. -/
namespace PrimeFactors.PascalFiveChoiceRate
open Finset PascalReadingScoreTable PascalFiveChoiceAggregation PascalFiveClassChooser

private noncomputable def table : Fin 5 → Finset (ℕ×ℕ) := ![row17,row19,row23,row29,row31]
private theorem verified (i : Fin 5) : bins (prime i)=table i := by
  fin_cases i
  · exact checked17
  · exact checked19
  · exact checked23
  · exact checked29
  · exact checked31

private noncomputable def countBelow (i : Fin 5) (t : ℕ) :=
  ((table i).filter (fun z => z.2*(5322240/(prime i-1))≤t)).card

private theorem actual_low (i : Fin 5) (t : ℕ) : low i t=countBelow i t := by
  unfold low score countBelow
  rw [←verified]
  exact below (l:=prime i) _ _

/-- Each cell is an ordered pair of unit residues. -/
theorem exact_count : (hits winner).card=17858229020160 := by
  rw [aggregate]
  simp_rw [actual_low]
  decide +kernel

theorem finite_rate : ((hits winner).card:ℝ)/Fintype.card Cell=2325290237/3688312320 := by
  rw [exact_count,card_cells]
  norm_num

open PascalMenuPrimePopulation in
theorem prime_box_rate (h : Estimates) :
    |((products (hits winner)).card:ℝ)/(products univ).card-2325290237/3688312320| ≤
      (2325290237/3688312320:ℝ)/2^239 := by
  have bound := event_bias h (hits winner)
  rw [finite_rate] at bound
  exact bound

open PascalMenuPrimePopulation PascalFiveFixedChoice in
/-- Same full-width population with the best fixed prime. -/
theorem fixed_box_rate (h : Estimates) :
    |((products (hits (fun _ => 0))).card:ℝ)/(products univ).card-129/256| ≤
      (129/256:ℝ)/2^239 := by
  have bound := event_bias h (hits (fun _ => 0))
  rw [seventeen,card_cells] at bound
  convert bound using 1 <;> norm_num


end PrimeFactors.PascalFiveChoiceRate
