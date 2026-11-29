import PrimeFactors.PeriodicMomentCongruence
import PrimeFactors.PeriodicEulerDerivative

/-! # The integral numerator from the prefix of each residue row

When a period NU sums to zero on every progression modulo U, its
generating polynomial has the factor 1-X^U. The following construction
identifies the quotient without any interpolation assumptions. -/

namespace PrimeFactors.PeriodicMomentRows

open Finset PeriodicMomentCongruence PeriodicEulerDerivative
open scoped Polynomial

noncomputable section

private abbrev mon (x : ℤ) (a : ℕ) : Polynomial ℚ := Polynomial.C (x:ℚ)*Polynomial.X^a

/-- The polynomial whose coefficients are successive partial sums along each row. -/
def rowPoly (χ : ℕ → ℤ) (N U : ℕ) : Polynomial ℚ :=
  ∑ j∈range U, ∑ t∈range N, mon (rowPrefix χ U j t) (j+U*t)

private theorem telescope (χ : ℕ → ℤ) (U j N : ℕ) :
    (∑ t∈range N, mon (rowPrefix χ U j t) (j+U*t))*(1-Polynomial.X^U) =
      (∑ t∈range N, mon (χ (j+U*t)) (j+U*t)) -
      mon (∑ t∈range N, χ (j+U*t)) (j+U*N) := by
  induction N with
  | zero => simp [mon]
  | succ N ih =>
    rw [sum_range_succ,add_mul,ih,sum_range_succ (f:=fun t => mon (χ (j+U*t)) _),
      sum_range_succ (f:=fun t => χ (j+U*t))]
    unfold rowPrefix
    rw [sum_range_succ]
    simp only [mon,Int.cast_add,map_add,Nat.mul_succ,←Nat.add_assoc,pow_add]
    ring

private theorem geometry (N U : ℕ) :
    denominator N (U*·)*(1-Polynomial.X^U)=1-Polynomial.X^(U*N) := by
  unfold PeriodicEulerDerivative.denominator
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,add_mul,ih,Nat.mul_succ,pow_add]; ring

private theorem blocks {R : Type*} [AddCommMonoid R] (d U : ℕ) (f : ℕ → R) :
    ∑ a∈range (d*U),f a = ∑ j∈range U, ∑ t∈range d, f (j+U*t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib,Nat.mul_comm U d,Nat.add_comm (d*U)]

/-- Cross-multiplied generating function for the complete period. -/
theorem cross {χ : ℕ → ℤ} {N U : ℕ}
    (cancel : ∀ j<U, ∑ t∈range N, χ (j+U*t)=0) :
    numerator (U*N) χ * PeriodicEulerDerivative.denominator N (U*·) =
      rowPoly χ N U*(1-Polynomial.X^(U*N)) := by
  have eq : rowPoly χ N U*(1-Polynomial.X^U)=numerator (U*N) χ := by
    unfold rowPoly numerator
    rw [sum_mul,Nat.mul_comm U N,blocks]
    apply sum_congr rfl
    intro j hj
    simpa [mon,cancel j (mem_range.mp hj)] using telescope χ U j N
  rw [←eq,←geometry N U]
  ring

private theorem row_jet (χ : ℕ → ℤ) (N U m : ℕ) :
    jet m (series (rowPoly χ N U))=(numeratorMoment χ N U m:ℚ) := by
  simp only [rowPoly,mon,map_sum,jet_sum,map_mul,series_C,jet_const_mul,monomial_jet,numeratorMoment]
  push_cast
  rfl

/-- The previously abstract recurrence holds for the actual regular quotient. -/
theorem recurrence (χ : ℕ → ℤ) {N : ℕ} (pos : 0<N) (U : ℕ) :
    Recurrence N U (numeratorMoment χ N U)
      (fun m => jet m (quotient (rowPoly χ N U) N (U*·))) := by
  intro m
  rw [←row_jet]
  simpa [PeriodicMomentCongruence.denominator] using
    quotient_leibniz (rowPoly χ N U) pos (U*·) m

/-- The classical finite negative-integer reading at index minus m. -/
def reading (D : ℕ) (χ : ℕ → ℤ) (m : ℕ) : ℚ :=
  -bernoulliValue D χ m/((m:ℚ)+1)

theorem reading_jet {χ : ℕ → ℤ} {N U : ℕ} (np : 0<N) (up : 0<U)
    (cancel : ∀ j<U, ∑ t∈range N, χ (j+U*t)=0) (m : ℕ) :
    reading (U*N) χ m = jet m (quotient (rowPoly χ N U) N (U*·)) := by
  unfold reading
  rw [bernoulli_jet (Nat.mul_pos up np) χ (rowPoly χ N U) np (U*·) (cross cancel) m]
  push_cast
  field_simp
  ring

theorem reading_row {χ : ℕ → ℤ} {N k : ℕ} (odd : Odd N)
    (cancel : ∀ j<2^k, ∑ t∈range N, χ (j+2^k*t)=0) (m : ℕ) :
    (N:ℚ)*reading (2^k*N) χ m + ((∑ j∈range (2^k),rowWeight χ N (2^k) j*(j:ℤ)^m : ℤ):ℚ)
      ∈ multiples k := by
  rw [reading_jet odd.pos (by positivity) cancel]
  exact row_formula odd cancel (recurrence χ odd.pos (2^k)) m

end

end PrimeFactors.PeriodicMomentRows
