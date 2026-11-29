import PrimeFactors.EighthClassNumberTransform
import Mathlib.Tactic

/-! # Integer moments for values at zero and minus eight

For a character of period d the classical generalized Bernoulli formula
has numerator power9 and denominator 90d at minus eight. All finite
identities below are independent of the analytic identification. -/

namespace PrimeFactors.NegativeEightMoments

open Finset

/-- The integral polynomial -10 d^9 B₉(a/d). -/
def power9 (d a : ℤ) : ℤ :=
  -10*a^9+45*d*a^8-60*d^2*a^7+42*d^4*a^5-20*d^6*a^3+3*d^8*a

/-- Exact integer numerator for the period under consideration. -/
noncomputable def moment (d : ℕ) (χ : ℕ → ℤ) : ℤ :=
  ∑ a∈range d, χ a * power9 d a

/-- Exact first moment, using the same residue representatives. -/
noncomputable def first (d : ℕ) (χ : ℕ → ℤ) : ℤ :=
  ∑ a∈range d, χ a * (a:ℤ)

/-- Finite Bernoulli value. A field L-value identification is a separate input. -/
noncomputable def value (d : ℕ) (χ : ℕ → ℤ) : ℚ := (moment d χ : ℚ)/(90*(d:ℚ))

/-- Equality modulo 2^k in the rationals with odd denominator. -/
def Delta (k : ℕ) (x y : ℚ) : Prop :=
  ∃ z w : ℤ, Odd w ∧ (w:ℚ)*(x-y)=(2:ℚ)^k*z

theorem complement (d a : ℤ) : power9 d (d-a) = -power9 d a := by unfold power9; ring

/-- The generalized Bernoulli distribution relation for doubling a period,
after clearing its denominator. -/
theorem double_polynomial (d a : ℤ) :
    power9 (2*d) a + power9 (2*d) (a+d) = 2*power9 d a := by unfold power9; ring

private theorem double_sum (F : ℕ → ℤ) (d : ℕ) :
    ∑ a∈range (2*d), F a = ∑ a∈range d, (F a + F (a+d)) := by
  rw [two_mul,sum_range_add, sum_add_distrib]
  simp only [Nat.add_comm d]

private theorem double_moment {d : ℕ} {χ : ℕ → ℤ} (h : Function.Periodic χ d) :
    moment (2*d) χ=2*moment d χ := by
  unfold moment
  rw [double_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [h a,←mul_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,double_polynomial]
  ring

private theorem double_mass {d : ℕ} {χ : ℕ → ℤ} (h : Function.Periodic χ d)
    (zero : ∑ a∈range d, χ a=0) : ∑ a∈range (2*d), χ a=0 := by
  rw [double_sum]
  simp only [h _,sum_add_distrib,zero,add_zero]

private theorem double_first {d : ℕ} {χ : ℕ → ℤ} (h : Function.Periodic χ d)
    (zero : ∑ a∈range d, χ a=0) : first (2*d) χ=2*first d χ := by
  unfold first
  rw [double_sum]
  simp only [h _,Nat.cast_add,mul_add,sum_add_distrib,←sum_mul,zero,zero_mul,add_zero,two_mul]

/-- Enlarging the period by a power of two leaves the two normalized moments
unchanged. The same periodic function is used throughout. -/
theorem refine_dyadic {d : ℕ} {χ : ℕ → ℤ} (h : Function.Periodic χ d)
    (zero : ∑ a∈range d, χ a=0) (r : ℕ) :
    moment (2^r*d) χ=(2:ℤ)^r*moment d χ ∧ first (2^r*d) χ=(2:ℤ)^r*first d χ := by
  suffices both : (∑ a∈range (2^r*d),χ a)=0 ∧
      moment (2^r*d) χ=(2:ℤ)^r*moment d χ ∧ first (2^r*d) χ=(2:ℤ)^r*first d χ from both.2
  induction r with
  | zero => simpa using zero
  | succ r ih =>
    have hp : Function.Periodic χ (2^r*d) := by simpa using h.nat_mul (2^r)
    rw [pow_succ',Nat.mul_assoc,pow_succ']
    exact ⟨double_mass hp ih.1,by rw [double_moment hp,ih.2.1,mul_assoc],
      by rw [double_first hp ih.1,ih.2.2,mul_assoc]⟩

end PrimeFactors.NegativeEightMoments
