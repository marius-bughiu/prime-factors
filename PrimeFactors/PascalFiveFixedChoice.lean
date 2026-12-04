import PrimeFactors.PascalFiveClassChooser
import PrimeFactors.PascalReadingGlobalLabels

/-! Exact fixed-prime baselines for the five-prime Pascal chooser. -/
namespace PrimeFactors.PascalFiveFixedChoice

open Finset PascalReadingCurve PascalReadingGlobalLabels PascalFiveClassChooser
open private PrimeFactors.PascalReadingGlobalLabels.row_one from PrimeFactors.PascalReadingGlobalLabels

/-- Each singleton label has exactly one input, so its label count equals
the number of successful residue pairs for this fixed prime. -/
theorem local_total {l : ℕ} [Fact l.Prime] (large : 3<l) :
    (∑ a : (ZMod l)ˣ, (singles (a : ZMod l)).card)=(l-1)*((l-1)/2)+1 := by
  calc
    _ = frequency (ZMod l) 1 := sum_congr rfl fun a _ => (PrimeFactors.PascalReadingGlobalLabels.row_one a).symm
    _ = _ := (histogram large).2.1

private theorem projected_sum (i : Fin 5) (w : Local i → ℕ) :
    (∑ a : Vec, w (a i))=(∑ v,w v)*(5322240/(prime i-1)) := by
  classical
  have maps : Set.MapsTo (fun (a : Vec) => a i) (univ : Finset Vec) (univ : Finset (Local i)) :=
    fun _ _ => mem_univ _
  have parts := sum_fiberwise_of_maps_to' maps w
  simpa only [sum_const,nsmul_eq_mul,PascalFiveClassChooser.fiber,←mul_sum,mul_comm _ (∑ _,_)] using parts.symm

private theorem sizes : ∀ i : Fin 5, 3<prime i := by decide +kernel

theorem fixed_count (i : Fin 5) :
    (hits (fun _ => i)).card=((prime i-1)*((prime i-1)/2)+1)*(5322240/(prime i-1))^2 := by
  rw [card_hits]
  rw [←sum_mul,projected_sum i (fun v => (singles (v : ZMod (prime i))).card),
    local_total (sizes i),pow_two,Nat.mul_assoc]

/-- Probability with uniformly sampled ordered unit pairs modulo the full wheel. -/
theorem fixed_rate (i : Fin 5) :
    ((hits (fun _ => i)).card : ℚ)/5322240^2=1/2+1/((prime i-1 : ℕ) : ℚ)^2 := by
  rw [fixed_count]
  exact (by decide +kernel : ∀ j : Fin 5,
    ((((prime j-1)*((prime j-1)/2)+1)*(5322240/(prime j-1))^2 : ℕ) : ℚ)/5322240^2=
      1/2+1/((prime j-1 : ℕ) : ℚ)^2) i

theorem seventeen : (hits (fun _ => (0 : Fin 5))).card=14273768678400 :=
  (fixed_count 0).trans (by decide +kernel)

theorem seventeen_rate : ((hits (fun _ => (0 : Fin 5))).card : ℚ)/5322240^2=129/256 :=
  (fixed_rate 0).trans (by decide +kernel)

/-- Prime 17 attains the best fixed choice. -/
theorem best_fixed (i : Fin 5) : (hits (fun _ => i)).card≤(hits (fun _ => (0 : Fin 5))).card := by
  rw [fixed_count,seventeen]
  exact (by decide +kernel : ∀ j : Fin 5,
    ((prime j-1)*((prime j-1)/2)+1)*(5322240/(prime j-1))^2≤14273768678400) i

end PrimeFactors.PascalFiveFixedChoice
