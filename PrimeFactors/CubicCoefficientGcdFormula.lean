import PrimeFactors.CubicCanonicalPartition
import PrimeFactors.CubicMixedCanonical

/-! A closed integer formula for the size of the complete fixed-coefficient
sample. Evaluation requires both local primes, independently of the size of
the coefficient plane being counted. -/
namespace PrimeFactors.CubicCoefficientGcdFormula

open Finset CubicFixedSpectra CubicIrreducibleFamily CubicIrreducibleFamilyCount
open CubicCoefficientPopulation CubicCoefficientSampling
variable {p q : ℕ} [Fact p.Prime]

def splitCount (p q : ℕ) :=
  let m:=p-1
  let g:=m.gcd (q-1)
  (g^2+3*(m.gcd (q^2-1))+2*(m.gcd (q^2+q+1))-6*g)/6

def mixedCount (p q : ℕ) :=
  ((q-1).gcd (p^2-1)+(q-p).gcd (p^2-1)-2*((p-1).gcd (q-1)))/2

def irreducibleCount (p q : ℕ) :=
  (contribution p (q-1)+contribution p (q-p)+contribution p (p+q+1))/3

/-- Add exactly the repeated-root contribution when all inputs are allowed. -/
def localCount (p q : ℕ) (squarefree : Bool) :=
  splitCount p q+mixedCount p q+irreducibleCount p q+(if squarefree then 0 else (p-1).gcd (q-1))

theorem types (op : p≠2) (lt : p<q) :
    (CubicSplitCanonical.baseRows p q).card=splitCount p q ∧
    (CubicMixedCanonical.mixedRows p q).card=mixedCount p q ∧
    (matching p q).card=irreducibleCount p q := by
  have a:=CubicSplitCanonical.exact_count (p:=p) (by omega : 0<q)
  have b:=CubicMixedCanonical.exact_count op lt
  have c:=numerator (p:=p) q (by omega)
  simp only [Nat.gcd_comm (q-1) (p-1),Nat.gcd_comm (q^2-1) (p-1),Nat.gcd_comm (q^2+q+1) (p-1)] at a
  rw [gap,Nat.sub_eq_zero_of_le lt.le,zero_add,Nat.add_comm q p] at c
  simp only [splitCount,mixedCount,irreducibleCount]
  omega

theorem local_count (op : p≠2) (lt : p<q) (b : Bool) :
    (localRows p q b).card=localCount p q b := by
  obtain ⟨spl,mix,irr⟩:=types op lt
  have size:=CubicCanonicalPartition.partition (p:=p) (q:=q) op
  change (CubicSplitCanonical.baseRows p q).card+(CubicMixedCanonical.mixedRows p q).card+_= _ at size
  rw [spl,mix,irr] at size
  cases b with
  | false => rw [CubicRepeatedFixedCount.difference (by omega : 0<q),←size];rfl
  | true => simpa [localCount] using size.symm


/-- Count actual public congruences over all coefficient pairs at the product. -/
theorem global_count [Fact q.Prime] (op : p≠2) (lt : p<q) (co : p.Coprime q) (b : Bool) :
    ((sample co (pool b p) (pool b q)) ∩ tested (p*q)).card=(localCount p q b)^2 := by
  rw [CubicReciprocalPopulation.counts,local_count op lt]

end PrimeFactors.CubicCoefficientGcdFormula
