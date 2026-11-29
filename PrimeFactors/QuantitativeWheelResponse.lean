import PrimeFactors.PeriodicWheelObstruction
import PrimeFactors.PeriodicColumnSpectrum
import PrimeFactors.PeriodicSpectrumEnergy

/-!
# A quantitative lower bound on surviving wheel responses

Arbitrary complex weights at all selected periods produce a finite spectrum
of at most B² frequencies. Every sufficiently long block of genuine composite
cores in the public progression contains an aggregate column of substantial
magnitude relative to the target. These are individual column norms.
Multiplication by the actual divisor sums and addition of those terms can
introduce further cancellation.
-/

namespace PrimeFactors.QuantitativeWheelResponse
open Finset PeriodicWheelObstruction
set_option exponentiation.threshold 8192

/-- Pointwise column magnitude on a block of T progression entries. -/
theorem surviving_block {N B a r T : ℕ} (periods : Finset ℕ) (weights : ℕ → ℕ → ℂ)
    (prime : a.Prime) (six : 6 < a) (after : B < a)
    (cap : ∀ m ∈ periods, 0 < m ∧ m ≤ B)
    (wheel : N.Coprime 6) (res : Nat.ModEq 6 (a*r) N) (rcap : r < 6)
    (large : 5*a ≤ 4*N) (room : 2 * B^4 ≤ T) (tp : 0 < T) (t : ℕ)
    (window : ∀ k < T, 4*N < 5*point a r (t+k) ∧ point a r (t+k) < N) :
    ∃ k < T, let x := point a r (t+k)
      4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧
      ‖score N N periods weights‖^2 ≤ 2 * (B : ℝ)^2 * ‖score N x periods weights‖^2 := by
  obtain ⟨F, ref, per, anchor, bridge⟩ := periodic_presentation periods weights (by omega)
    prime six (fun m hm => ⟨(cap m hm).1, (cap m hm).2.trans_lt after⟩) res rcap
  obtain ⟨S, c, card, orders, expand⟩ := PeriodicColumnSpectrum.decompose periods F cap
  have repr (k : ℕ) : PeriodicSpectrumEnergy.value S c k = ∑ m ∈ periods, F m k := by
    apply (expand k).symm.trans
    apply sum_congr rfl
    intro m hm
    have e : F m (k%m + (k/m)*m) = F m (k%m) := (per m hm).nat_mul (k/m) (k%m)
    rw [Nat.mul_comm (k/m) m, Nat.mod_add_div] at e
    exact e.symm
  have roots (z : ℂ) (hz : z ∈ S) : ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ z^m = 1 := by
    obtain ⟨m, hm, unity⟩ := orders z hz
    exact ⟨m, (cap _ hm).1, (cap _ hm).2, unity⟩
  obtain ⟨k, hk, response⟩ := PeriodicSpectrumEnergy.window S c roots card room tp t ref
  obtain ⟨lo, hi⟩ := window k (mem_range.mp hk)
  obtain ⟨proper, composite, cop⟩ := unresolved prime wheel res large lo
  rw [repr, anchor, repr, bridge _ lo hi.le] at response
  exact ⟨k, mem_range.mp hk, lo, hi, proper, composite, cop, response⟩

/-- At unit target normalization, at least 2^1840 distinct genuine composite
cores each have a complex response of magnitude at least 2⁻⁴¹. -/
theorem full_size_population {N : ℕ} (periods : Finset ℕ) (weights : ℕ → ℕ → ℂ)
    (bits : 2^2047 ≤ N) (wheel : N.Coprime 6)
    (cap : ∀ m ∈ periods, 0 < m ∧ m ≤ 2^40) (unit : ‖score N N periods weights‖ = 1) :
    ∃ f : Fin (2^1840) → ℕ, Function.Injective f ∧ ∀ i,
      4*N < 5*f i ∧ f i < N ∧ 1 < f i ∧ ¬(f i).Prime ∧ (f i).Coprime 6 ∧
      1/(2 : ℝ)^41 ≤ ‖score N (f i) periods weights‖ := by
  let T := 2 * ((2 : ℕ)^40)^4
  have room : 5*((6*(2*2^40))*(2^1840*T+2)) < N :=
    (by decide +kernel : 5*((6*(2*2^40))*(2^1840*(2*((2:ℕ)^40)^4)+2)) < 2^2047).trans_le bits
  apply disjoint_blocks (by decide : 6 ≤ 2^40) room (fun x =>
    4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧ 1/(2 : ℝ)^41 ≤ ‖score N x periods weights‖)
  intro a r prime bigger _ res rcap large t window
  obtain ⟨k, hk, lo, hi, proper, composite, cop, response⟩ := surviving_block periods weights prime
    ((by decide : 6 < 2^40).trans bigger) bigger cap wheel res rcap large (le_refl T)
    (by dsimp [T]; positivity) t window
  refine ⟨k, hk, lo, hi, proper, composite, cop, ?_⟩
  rw [unit] at response
  apply (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 1/2^41) (norm_nonneg _)).mp
  norm_num at response ⊢
  linarith only [response]

end PrimeFactors.QuantitativeWheelResponse
