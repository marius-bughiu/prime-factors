import PrimeFactors.DivisorGridControls
import PrimeFactors.DivisorSum
import PrimeFactors.DivisorMassProgression
import PrimeFactors.WheelKnownDivisorMass

/-! Actual divisor mass left after subtracting the known wheel terms and
the target multiples. All masses below use the true sum-of-divisors function. -/
namespace PrimeFactors.ActualWheelNuisance
open Finset DivisorGridControls
open ArithmeticFunction (sigma)
open scoped Classical
set_option exponentiation.threshold 8192

/-- At cutoff 4N and gcd(N,6)=1, the degrees divisible by N are exactly
the four degrees with wheel residual N. -/
noncomputable def remaining (N m r : ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%m = r%m ∧ ¬wheel23 d ∧ ¬N ∣ d), sigma 1 d

theorem target_mass {N : ℕ} (pos : 0 < N) (cop : N.Coprime 6) :
    (∑ d ∈ (Icc 1 (4*N)).filter (fun d => N ∣ d),sigma 1 d) = 15 * sigma 1 N := by
  have same : (Icc 1 (4*N)).filter (fun d => N ∣ d) =
      (Icc 1 4).image (fun k => k*N) := by
    ext d
    constructor
    · intro h
      obtain ⟨inside,k,rfl⟩ := mem_filter.mp h
      obtain ⟨lb,ub⟩ := mem_Icc.mp inside
      rw [Nat.mul_comm N k] at lb ub ⊢
      apply mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,(Nat.mul_le_mul_right_iff pos).mp ub⟩,rfl⟩
      by_contra! h
      have : k=0 := by omega
      simp [this] at lb
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      have bounds := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) pos,
        Nat.mul_le_mul_right _ bounds.2⟩,dvd_mul_left ..⟩
  rw [same,sum_image (fun _ _ _ _ he => Nat.mul_right_cancel pos he),
    show (15 : ℕ) = ∑ k ∈ Icc 1 4, sigma 1 k by decide +kernel,sum_mul]
  apply sum_congr rfl
  intro k hk
  obtain ⟨lb,ub⟩ := mem_Icc.mp hk
  have d : k ∣ 6^2 := by interval_cases k <;> decide
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (Nat.Coprime.of_dvd_left d (cop.symm.pow_left 2))

private theorem target_bound {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) :
    15 * sigma 1 (p*q) ≤ 60*(p*q) := by
  rw [sigma_semiprime pp qp ne]
  have a := Nat.le_mul_of_pos_right p qp.pos
  have b := Nat.le_mul_of_pos_left q pp.pos
  have := Nat.mul_pos pp.pos qp.pos
  omega

/-- Dropping all recognizable or target degrees can lower a single bin by
at most the total recognizable mass and the four target contributions. -/
theorem removing_known {N m r : ℕ} :
    (∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%m = r%m),sigma 1 d) ≤
    remaining N m r + (∑ d ∈ (Icc 1 (4*N)).filter wheel23,sigma 1 d) +
      ∑ d ∈ (Icc 1 (4*N)).filter (fun d => N ∣ d),sigma 1 d := by
  simp only [remaining,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases h : d%m=r%m <;> by_cases w : wheel23 d <;> by_cases t : N ∣ d <;>
    simp [h,w,t]

theorem remaining_le_raw (N m r : ℕ) :
    remaining N m r ≤ ∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%m = r%m),sigma 1 d := by
  apply sum_le_sum_of_subset
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

/-- Splitting an actual bin into known terms, target multiples and the
remaining mass is exact for a composite target coprime to six. -/
theorem partition {N : ℕ} (size : 1 < N) (cop : N.Coprime 6) (comp : ¬N.Prime)
    (m r : ℕ) :
    DivisorMassProgression.mass (4*N) m r = remaining N m r +
      (∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%m=r%m ∧ wheel23 d), sigma 1 d) +
        ∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%m=r%m ∧ N ∣ d), sigma 1 d := by
  simp only [DivisorMassProgression.mass,remaining,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have disj : N ∣ d → ¬wheel23 d := by
    intro divides known
    rcases known N (Nat.mem_divisors.mpr ⟨divides,by have := (mem_Icc.mp hd).1; omega⟩) cop
      with one | prime
    · omega
    · exact comp prime
  by_cases h : d%m=r%m <;> by_cases t : N ∣ d <;> by_cases w : wheel23 d <;>
    simp_all

/-- At the same residues as 437, only the fourth target multiple enters
the positive bin and none enters the negative one. -/
theorem same_target_weights {N : ℕ} (res : Nat.ModEq 156 N 437) (h : ℕ) (hh : h ∈ Icc 1 4) :
    ((h*N)%13 = 6 ↔ h=4) ∧ (h*N)%12 ≠ 7 := by
  have a := (res.of_dvd (by decide : 13 ∣ 156)).mul_left h
  have b := (res.of_dvd (by decide : 12 ∣ 156)).mul_left h
  change (h*N)%13 = (h*437)%13 at a
  change (h*N)%12 = (h*437)%12 at b
  rw [a,b]
  obtain ⟨lb,ub⟩ := mem_Icc.mp hh
  interval_cases h <;> decide

/-- A gap between the raw masses persists after subtracting all known
contributions, provided the stated budgets are small enough. -/
private theorem transfer {N : ℕ} (large : 8192 ≤ N) (cop : N.Coprime 6)
    (target : 15 * sigma 1 N ≤ 60*N)
    (gap : (4*(N:ℝ))^2 / 96 +
      ((∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%12 = 7%12), sigma 1 d : ℕ) : ℝ) <
      ((∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%13 = 6%13), sigma 1 d : ℕ) : ℝ))
    (known : ((∑ d ∈ (Icc 1 (4*N)).filter wheel23, sigma 1 d : ℕ) : ℝ) <
      (4*(N:ℝ))^2 / 128) :
    (4*(N:ℝ))^2 / 512 + (remaining N 12 7 : ℝ) < remaining N 13 6 := by
  let raw (m r : ℕ) := ∑ d ∈ (Icc 1 (4*N)).filter (fun d => d%m=r%m), sigma 1 d
  let recognized := ∑ d ∈ (Icc 1 (4*N)).filter wheel23,sigma 1 d
  change _ + (raw 12 7 : ℝ) < (raw 13 6 : ℝ) at gap
  change (recognized : ℝ) < _ at known
  have hi := removing_known (N:=N) (m:=13) (r:=6)
  rw [target_mass (by omega) cop] at hi
  have pos : (raw 13 6 : ℝ) ≤ (remaining N 13 6 : ℝ) + recognized + 60*N :=
    by exact_mod_cast hi.trans (Nat.add_le_add_left target _)
  have neg : (remaining N 12 7 : ℝ) ≤ (raw 12 7 : ℝ) :=
    by exact_mod_cast remaining_le_raw N 12 7
  have nlarge : 8192 ≤ (N:ℝ) := by exact_mod_cast large
  have npos : 0 < (N:ℝ) := by linarith only [nlarge]
  nlinarith only [gap,known,pos,neg,mul_le_mul_of_nonneg_right nlarge npos.le,npos]

/-- The actual off-target divisor sums that cancel at 437 have a strictly
positive quadratic excess at every full-size semiprime in the same model.
The statement is unconditional and does not suppose any individual divisor
sum is a free variable. -/
theorem full_size {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (cop : (p*q).Coprime 6) (bits : 2^2047 ≤ p*q) :
    (4*((p*q : ℕ):ℝ))^2 / 512 + (remaining (p*q) 12 7 : ℝ) <
      remaining (p*q) 13 6 := by
  have big : 2^2049 ≤ 4*(p*q) :=
    (by decide +kernel : 2^2049 = 4*2^2047) ▸ Nat.mul_le_mul_left 4 bits
  apply transfer ((by decide +kernel : 8192 ≤ 2^2047).trans bits) cop (target_bound pp qp ne)
  · simpa only [DivisorMassProgression.mass, Nat.cast_mul, Nat.cast_ofNat] using
      DivisorMassProgression.separation ((by decide +kernel : 2^2047 ≤ 2^2049).trans big)
  · simpa only [WheelKnownDivisorMass.known, Nat.cast_mul, Nat.cast_ofNat] using
      WheelKnownDivisorMass.known_upper big

/-- When the same weight seven is used to read a factor sum, the error caused
by setting the residual to zero is greater than 2^4086 in sum units. -/
theorem normalized_error {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (cop : (p*q).Coprime 6) (bits : 2^2047 ≤ p*q) :
    (2:ℝ)^4086 < ((remaining (p*q) 13 6 : ℝ) - remaining (p*q) 12 7)/7 := by
  have bound := full_size pp qp ne cop bits
  have lower : (2:ℝ)^2047 ≤ ((p*q : ℕ):ℝ) := by exact_mod_cast bits
  have square := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^2047) lower 2
  have numerical : 7*(2:ℝ)^4086 < 16*((2:ℝ)^2047)^2/512 := by norm_num
  linarith only [bound,square,numerical]

end PrimeFactors.ActualWheelNuisance
