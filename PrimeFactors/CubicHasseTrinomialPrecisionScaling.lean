import PrimeFactors.CubicHasseTrinomial
import Mathlib.Data.Nat.Factorization.Basic

/-! Positive scalar normalizations of the three-term recurrence. The two
divisibilities require both symbolic coefficients to be integers at every step. -/
namespace PrimeFactors.CubicHasseTrinomialPrecisionScaling
open CubicHasseTrinomial

def Step (f : ℕ → ℕ) (k : ℕ) : Prop :=
  (k+2)*f (k+1) ∣ 3*(2*k+3)*f (k+2) ∧ (k+2)*f k ∣ 3*(k+1)*f (k+2)

def IntegralSteps (f : ℕ → ℕ) : Prop := (∀ n, 0 < f n) ∧ ∀ k, Step f k

theorem factorial_steps : IntegralSteps Nat.factorial := by
  refine ⟨Nat.factorial_pos, fun k => ⟨⟨3*(2*k+3), ?_⟩, ⟨3*(k+1)^2, ?_⟩⟩⟩ <;>
    simp only [Nat.factorial_succ] <;> ring

noncomputable def scaled (n : ℕ) : ℤ := n.factorial * T ℤ n

theorem scaled_step (k : ℕ) :
    scaled (k+2) = 3*(2*(k:ℤ)+3)*scaled (k+1)+3*((k:ℤ)+1)^2*scaled k := by
  unfold scaled
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linear_combination ((k:ℤ)+1)*(k.factorial:ℤ)*step (R:=ℤ) k

private theorem bound {f : ℕ → ℕ} (a c : ℕ) (pos : ∀n, 0<f n)
    (coeff : ∀k, a≤k → Step f k) {r : ℕ} (prime : r.Prime) (other : r ≠ 3)
    (seed : ∀n≤a+1, n.factorial.factorization r≤(f n).factorization r+c) (n : ℕ) :
    n.factorial.factorization r ≤ (f n).factorization r+c := by
  have nthree : ¬r ∣ 3 := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).not.mpr other
  have zero3 := Nat.factorization_eq_zero_of_not_dvd nthree
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases early : n≤a+1
    · exact seed n early
    match n with
    | 0 | 1 => omega
    | k+2 =>
      obtain ⟨first,second⟩ := coeff k (by omega)
      have right := ih (k+1) (by omega)
      have left := ih k (by omega)
      have pos₀ := (pos k).ne'
      have pos₁ := (pos (k+1)).ne'
      have pos₂ := (pos (k+2)).ne'
      have c₁ : k+1 ≠ 0 := by omega
      have c₂ : k+2 ≠ 0 := by omega
      have c₃ : 2*k+3 ≠ 0 := by omega
      have prod {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
          (u*v).factorization r = u.factorization r + v.factorization r := by
        simp [Nat.factorization_mul hu hv]
      have fs (j : ℕ) : (j+1).factorial.factorization r =
          (j+1).factorization r + j.factorial.factorization r := by
        rw [Nat.factorial_succ,prod (by omega) j.factorial_ne_zero]
      rw [fs (k+1),show k+1+1=k+2 by omega]
      by_cases div : r ∣ 2*k+3
      · have unit : ¬r ∣ k+1 := by
          intro d
          have d' : r ∣ 2*(k+1) := dvd_mul_of_dvd_right d _
          have no := Nat.dvd_sub div d'
          rw [show 2*k+3-2*(k+1)=1 by omega] at no
          exact prime.not_dvd_one no
        have zero1 := Nat.factorization_eq_zero_of_not_dvd unit
        have bound := (Nat.factorization_le_iff_dvd (mul_ne_zero c₂ pos₀)
          (mul_ne_zero (mul_ne_zero (by decide : 3≠0) c₁) pos₂)).mpr second r
        rw [prod c₂ pos₀,prod (mul_ne_zero (by decide : 3≠0) c₁) pos₂,
          prod (by decide) c₁,zero3,zero1,zero_add,zero_add] at bound
        rw [fs k,zero1,zero_add]
        omega
      · have zero := Nat.factorization_eq_zero_of_not_dvd div
        have bound := (Nat.factorization_le_iff_dvd (mul_ne_zero c₂ pos₁)
          (mul_ne_zero (mul_ne_zero (by decide : 3≠0) c₃) pos₂)).mpr first r
        rw [prod c₂ pos₁,prod (mul_ne_zero (by decide : 3≠0) c₃) pos₂,
          prod (by decide) c₃,zero3,zero,zero_add,zero_add] at bound
        omega

/-- Every monic termwise integral rescaling carries at least the full
factorial valuation at each prime other than three. -/
theorem factorial_minimal {f : ℕ → ℕ} (h : IntegralSteps f) {r : ℕ}
    (prime : r.Prime) (other : r ≠ 3) (n : ℕ) :
    n.factorial.factorization r ≤ (f n).factorization r := by
  have seed : ∀j≤0+1, j.factorial.factorization r≤(f j).factorization r+0 := by
    intro j hj
    interval_cases j <;> simp
  simpa using bound 0 0 h.1 (fun k _ => h.2 k) prime other seed n

/-- Starting with the two states at a and a+1, even a non-nested positive
integer normalization must absorb the factorial growth after that boundary. -/
theorem block_minimal {f : ℕ → ℕ} (a : ℕ) (pos : ∀n, 0<f n)
    (coeff : ∀k, a≤k → Step f k) {r : ℕ} (prime : r.Prime) (other : r ≠ 3) (n : ℕ) :
    n.factorial.factorization r ≤ (f n).factorization r+(a+1).factorial.factorization r := by
  apply bound a _ pos coeff prime other _ n
  intro j hj
  have cmp := (Nat.factorization_le_iff_dvd j.factorial_ne_zero (a+1).factorial_ne_zero).mpr
    (Nat.factorial_dvd_factorial hj) r
  omega

/-- Starting afresh at a,a+1 gives unit scales there and a rising factorial
over just the subsequent indices. -/
def blockScale (a n : ℕ) : ℕ := (a+2).ascFactorial (n-(a+1))

private theorem grow (a k : ℕ) (h : a≤k) :
    blockScale a (k+2)=(k+2)*blockScale a (k+1) := by
  unfold blockScale
  rw [show k+2-(a+1)=(k+1-(a+1))+1 by omega,Nat.ascFactorial_succ]
  rw [show a+2+(k+1-(a+1))=k+2 by omega]

theorem block_steps (a k : ℕ) (h : a≤k) : Step (blockScale a) k := by
  have nested : blockScale a k ∣ blockScale a (k+1) := by
    obtain eq|lt := eq_or_lt_of_le h
    · simp [←eq,blockScale]
    · have eq := grow a (k-1) (by omega)
      rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at eq
      rw [eq]
      exact dvd_mul_left _ _
  obtain ⟨u,hu⟩ := nested
  constructor
  · exact ⟨3*(2*k+3),by rw [grow a k h];ring⟩
  · exact ⟨3*(k+1)*u,by rw [grow a k h,hu];ring⟩

theorem block_attains (a k : ℕ) (start : a+1≤k) (r : ℕ) :
    (blockScale a k).factorization r+(a+1).factorial.factorization r=k.factorial.factorization r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le start
  have eq := Nat.factorial_mul_ascFactorial (a+1) d
  have pos : 0<(a+1+1).ascFactorial d := Nat.ascFactorial_pos (a+1) d
  simp only [blockScale,Nat.add_sub_cancel_left]
  rw [←eq,Nat.factorization_mul (a+1).factorial_ne_zero pos.ne']
  change ((a+2).ascFactorial d).factorization r+(a+1).factorial.factorization r =
    (a+1).factorial.factorization r+((a+1+1).ascFactorial d).factorization r
  rw [show a+1+1=a+2 by omega,add_comm]

end PrimeFactors.CubicHasseTrinomialPrecisionScaling
