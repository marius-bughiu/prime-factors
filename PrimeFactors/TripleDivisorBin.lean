import PrimeFactors.CoupledDivisorBin

/-! Three bins at period 56 cancel two independent off-target directions at 221.
The shared direction is σ(25)+σ(95), while the other is σ(55). The decomposition
uses multiplicativity without evaluating any of these sums or σ(221). -/
namespace PrimeFactors.TripleDivisorBin
open Finset DivisorAliasInterval DivisorGridControls CoupledDivisorBin
open ArithmeticFunction (sigma)

/-- In any remaining row set, a core with a single nonzero coefficient
forces that row's weight to vanish. This justifies each step of peeling. -/
theorem private_core_forces_zero {I : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    (a w : ℕ → ℤ) (nonzero : a i ≠ 0) (unique : ∀ j ∈ I, j ≠ i → a j = 0)
    (cancel : ∑ j ∈ I, w j * a j = 0) : w i = 0 := by
  have single : ∑ j ∈ I, w j * a j = w i * a i :=
    sum_eq_single_of_mem i hi (fun j hj h => by rw [unique j hj h, mul_zero])
  exact (mul_eq_zero.mp (single.symm.trans cancel)).resolve_right nonzero

private theorem expand {s : ℕ} (U : Finset ℕ) (known : ℤ) (sub : U ⊆ bin 221 4 56 s)
    (rest : (∑ d ∈ (bin 221 4 56 s) \ U, coeff d) = known) :
    mass 221 56 s = known + ∑ d ∈ U, coeff d := by rw [←rest, mass, sum_sdiff sub]

private theorem strip (h t : ℕ) (cop : h.Coprime t) :
    coeff (h*t) = (sigma 1 h : ℕ)*(sigma 1 t : ℕ) - (h*t : ℕ) - (1 : ℤ) := by
  simp [coeff, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop]

/-- Phases 24, 12, and 8 select the residues 32, 44, and 48 respectively. -/
theorem bins221 :
    mass 221 56 24 = 7234 + 15*((sigma 1 25 : ℕ) + (sigma 1 95 : ℕ) : ℤ) ∧
    mass 221 56 12 = 3515 + 7*((sigma 1 25 : ℕ) + (sigma 1 95 : ℕ) : ℤ) +
      28*(sigma 1 55 : ℕ) + 7*(sigma 1 221 : ℕ) ∧
    mass 221 56 8 = 7523 + 15*(sigma 1 55 : ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expand {200,760} 8196 (by decide +kernel) (by decide +kernel),
      sum_pair (by decide : (200 : ℕ) ≠ 760), show (200 : ℕ) = 8*25 by decide,
      show (760 : ℕ) = 8*95 by decide, strip 8 25 (by decide), strip 8 95 (by decide),
      show sigma 1 8 = 15 by decide +kernel]
    push_cast
    ring
  · rw [expand {100,380,660,884} 5543 (by decide +kernel) (by decide +kernel),
      sum_insert (by decide : (100 : ℕ) ∉ ({380,660,884} : Finset ℕ)),
      sum_insert (by decide : (380 : ℕ) ∉ ({660,884} : Finset ℕ)),
      sum_pair (by decide : (660 : ℕ) ≠ 884), show (100 : ℕ) = 4*25 by decide,
      show (380 : ℕ) = 4*95 by decide, show (660 : ℕ) = 12*55 by decide,
      show (884 : ℕ) = 4*221 by decide, strip 4 25 (by decide), strip 4 95 (by decide),
      strip 12 55 (by decide), strip 4 221 (by decide),
      show sigma 1 4 = 7 by decide +kernel, show sigma 1 12 = 28 by decide +kernel]
    push_cast
    ring
  · rw [expand {440} 7964 (by decide +kernel) (by decide +kernel), sum_singleton,
      show (440 : ℕ) = 8*55 by decide, strip 8 55 (by decide),
      show sigma 1 8 = 15 by decide +kernel]
    push_cast
    ring

/-- All nonzero rational cancellations on these three rows use every row:
the two nuisance columns are independent and their joint annihilator is a line. -/
theorem cancellation_iff (a b c : ℚ) :
    (∀ x y : ℚ, a*(15*x) + b*(7*x+28*y) + c*(15*y) = 0) ↔
    ∃ t : ℚ, a = -7*t ∧ b = 15*t ∧ c = -28*t := by
  constructor
  · intro h
    have hx := h 1 0
    have hy := h 0 1
    exact ⟨b/15, by linarith, by ring, by linarith⟩
  · rintro ⟨t,rfl,rfl,rfl⟩ x y
    ring

theorem weighted221 : -7*mass 221 56 24 + 15*mass 221 56 12 - 28*mass 221 56 8 =
    -185247 + 105*coeff 221 := by
  rw [bins221.1, bins221.2.1, bins221.2.2, coeff]
  ring

end PrimeFactors.TripleDivisorBin
