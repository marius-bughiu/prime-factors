import PrimeFactors.TiltedPhaseBoxes
import PrimeFactors.TiltedHybridMask

/-! Rounded costs of the step-six and step-twelve character estimates.
The conversion from single rectangles to the failure tails remains a
written argument with a reproducible integer evaluation. -/
namespace PrimeFactors.TiltedPhases
open TiltedPrefix (validAt chargeAt Block previous)
open TiltedSwap (duration period)
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(3, 332061, 3142669799474, 1),
   (4, 1271214, 478386670175, 3),
   (5, 4517516, 42914939032, 16),
   (6, 13137954, 3394679788, 96),
   (7, 32153087, 226042398, 583),
   (8, 67581061, 13492070, 3433),
   (9, 123896907, 688055, 20629),
   (10, 200545050, 31344, 124920),
   (11, 289424178, 1328, 749520),
   (56, 3236736971, 94, 2248560)]
  -- END GROUPS

theorem price :
    validAt duration 0 0 plan = true ∧
    TiltedPivotBudget.checkCellsFor TiltedSwap.base period
      (TiltedPivotBudget.profiles TiltedSwap.base TiltedSwap.selected).2 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 18612379136151809198557753203426669848489309198095072641007449034204565082314530545648917300455753673351189431505360257024 ∧
    1000*chargeAt duration 0 plan < 965*chargeAt duration 0 TiltedRadix.plan ∧
    152*(chargeAt duration 0 plan * 2^360) < 10*previous := by
  decide +kernel

theorem example_row :
    50500001*51600061 = 2605803132100061 ∧
    57*50500001+87*51600061 = 6805636164+24*385^2*158 ∧
    Nat.gcd 57 6 = 3 ∧ (57+87*2605803132100061)/6%6 = 4 ∧
    Nat.gcd 3 ((57+87*2605803132100061)/12) = 1 := by
  decide +kernel

end PrimeFactors.TiltedPhases
