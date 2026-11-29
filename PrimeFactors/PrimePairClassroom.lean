import PrimeFactors.SumResiduePrimePairs
namespace PrimeFactors.PrimePairClassroom
open Finset SumResiduePrimePairs

/-- The eight-bit version of the upper prime interval used at full size. -/
noncomputable def sample := (Ico ((283*128+199)/200) 256).filter Nat.Prime

private theorem sample_list : sample = {191,193,197,199,211,223,227,229,233,239,241,251} := by
  decide +kernel

/-- Every unordered pair is counted once. Only one of the ten products
congruent to four modulo seven has two equal factor residues. -/
theorem census :
    sample.card=12 ∧ (pairs sample).card=66 ∧ (hits sample 7).card=8 ∧
    ((pairs sample).filter (fun z => z.1*z.2%7=4)).card=10 ∧
    ((hits sample 7).filter (fun z => z.1*z.2%7=4)).card=1 := by
  rw [sample_list]
  decide +kernel

/-- The nearby products give opposite answers to the collision test. -/
theorem controls :
    191*233=44503 ∧ 199*223=44377 ∧
    44503%7=4 ∧ 44377%7=4 ∧
    (191,233)∈hits sample 7 ∧ (199,223)∈pairs sample ∧ (199,223)∉hits sample 7 := by
  rw [sample_list]
  decide +kernel

end PrimeFactors.PrimePairClassroom
