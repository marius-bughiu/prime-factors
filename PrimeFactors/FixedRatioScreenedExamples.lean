import PrimeFactors.FixedRatioScreenedRank
import PrimeFactors.FixedRatioPrefixExample

/-! Counts of the remaining square tests on the two certified full-size
examples and on the selected 32-bit common-prefix examples. -/
namespace PrimeFactors.FixedRatioScreenedExamples
open FixedRatioScreenedRank FixedRatioBandRanks FixedRatioBandExamples FixedRatioPrefixExample
open PlantedHeightExample (smallerFactor largerFactor)
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] QuotientStripFixedRationalPrimeBand.hits MixedPrefixSample.eligible
  MixedPrefixSample.primes smallerFactor largerFactor interiorSmaller interiorLarger

private theorem known {p q w r : ℕ} (rank : position p q w=r) (hn : (p*q).Coprime 6)
    (hz : (3*p+2*q).Coprime 6) (fit : r≤3*p+2*q+1) :
    work p q w=2*(r/6)+(if 0<r%6 then 1 else 0)+(if (if (3*p+2*q)%6=1 then 2 else 4)<r%6 then 1 else 0) := by
  unfold work
  rw [rank,Int.toNat_natCast]
  exact exact_rank hn hz fit

theorem certified : work smallerFactor largerFactor 5=1 ∧ work interiorSmaller interiorLarger 5=10176 := by
  obtain ⟨pa,pb⟩ := narrow_positions
  obtain ⟨a,b⟩ := narrow_examples
  obtain ⟨p1,n1,z1⟩ := data a
  obtain ⟨p2,n2,z2⟩ := data b
  constructor
  · rw [known (r:=1) pa.1 n1 z1 (by omega)]
    split_ifs <;> omega
  · rw [known (r:=30528) pb.1 n2 z2 (by omega)]
    split_ifs <;> omega

theorem common_prefix : work 40009 60013 widthCode=1 ∧ work 40009 58511 widthCode=7 := by
  constructor
  · rw [known (r:=1) early.2.1 (by decide) (by decide) (by decide)]
    decide
  · rw [known (r:=20) late.2.1 (by decide) (by decide) (by decide)]
    decide

end PrimeFactors.FixedRatioScreenedExamples
