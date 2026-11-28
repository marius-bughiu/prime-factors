import PrimeFactors.FixedRatioDyadicExample
import PrimeFactors.FixedRatioEdgeOffsetSearch

/-!
# Admitted products with the same leading bits and different offsets

The first comparison reuses two certified 2,048-bit inputs from the published
boundary test. The second uses two 34-bit products whose binary representations
differ in exactly one bit. The quantities compared are offsets above the public
base computed individually from each product.
-/
namespace PrimeFactors.FixedRatioEdgeOffsetControls
open FixedRatioPublicEdge (U)
open FixedRatioDyadicExample (sameInput sameP q missInput missP missQ)
open FixedRatioEdgeOffsetSearch (base)
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- The exact correction to the integer endpoint, in the known orientation. -/
def correction (p q : ℕ) : ℕ := 3*p+2*q-base (p*q)

/-- The first 527 product bits agree. The next bit distinguishes these inputs. -/
theorem shared_prefix :
    sameInput/2^1521 = missInput/2^1521 ∧ sameInput/2^1520 ≠ missInput/2^1520 := by
  decide +kernel

/-- One correction is one and the other has exactly 1,018 binary digits. -/
theorem full_size_distance :
    correction sameP q = 1 ∧ 2^1017+1 ≤ correction missP missQ ∧
      correction missP missQ < 2^1018 := by decide +kernel

/-- Any rule observing just the common prefix misses at least one actual
correction by at least 2^1016 labels, regardless of its computational cost. -/
theorem common_prediction (predict : ℕ → ℤ) :
    (2:ℤ)^1016 ≤ |predict (sameInput/2^1521)-(correction sameP q:ℤ)| ∨
    (2:ℤ)^1016 ≤ |predict (missInput/2^1521)-(correction missP missQ:ℤ)| := by
  rw [shared_prefix.1,full_size_distance.1]
  have gap : (2:ℤ)^1017+1 ≤ correction missP missQ := by exact_mod_cast full_size_distance.2.1
  have power : (2:ℤ)^1017=2*2^1016 := by norm_num
  rw [power] at gap
  by_contra! neither
  have first := (abs_lt.mp neither.1).2
  have last := (abs_lt.mp neither.2).1
  simp only [Nat.cast_one] at first
  linarith only [first,last,gap]

/-- Both products lie in the scaled public window. Their high 32 bits and
lowest bit agree. Their genuine 3:2 corrections differ by 10,008 labels. -/
theorem classroom :
    90073*128489=11573389697 ∧ 106877*108287=11573389699 ∧
    Nat.Prime 90073 ∧ Nat.Prime 128489 ∧ Nat.Prime 106877 ∧ Nat.Prime 108287 ∧
    (11573389697:ℕ)/4=11573389699/4 ∧ (11573389697:ℕ)%4=1 ∧ (11573389699:ℕ)%4=3 ∧
    6080*11573389697<4096*(2:ℕ)^34 ∧ 4096*(2:ℕ)^34≤6081*11573389697 ∧
    6080*11573389699<4096*(2:ℕ)^34 ∧ 4096*(2:ℕ)^34≤6081*11573389699 ∧
    (3*90073+2*128489:ℕ)=2*2^17+3*11573389697/2^17+160 ∧
    (3*106877+2*108287:ℕ)=2*2^17+3*11573389699/2^17+10168 := by
  norm_num

end PrimeFactors.FixedRatioEdgeOffsetControls
