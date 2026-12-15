import PrimeFactors.CharacterWindowMoment
import Mathlib.Data.Nat.Squarefree

/-! Removing square factors from a Jacobi denominator can only enlarge the
set of positive readings. Kernel choices are existential in all bounds. -/
namespace PrimeFactors.SquarefreeCharacter

open CharacterWindowMoment

/-- A positive reading survives removal of every square factor, even if
the square and its complement have a common prime divisor. -/
theorem kernel {d : ℕ} (three : d%4 = 3) :
    ∃ a : ℕ, a%4 = 3 ∧ a ∣ d ∧ Squarefree a ∧
      ∀ x : ℕ, jacobiSym (x : ℤ) d = 1 → jacobiSym (x : ℤ) a = 1 := by
  obtain ⟨a,b,ap,bp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < d by omega)
  have parity : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases (show b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 by omega) with h|h|h|h <;>
      rw [h] <;> decide
  have residue : a%4 = 3 := by
    rw [← eq, Nat.mul_mod] at three
    rcases parity with h|h
    · rw [h,zero_mul] at three
      omega
    · rw [h,one_mul,Nat.mod_mod] at three
      exact three
  refine ⟨a,residue,eq ▸ dvd_mul_left a (b^2),sf,?_⟩
  intro x pass
  rw [←eq,jacobiSym.mul_right' _ (pow_pos bp 2).ne' ap.ne',jacobiSym.pow_right] at pass
  rcases jacobiSym.trichotomy (x : ℤ) b with h|h|h
  · rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at pass
    contradiction
  · simpa only [h,one_pow,one_mul] using pass
  · simpa only [h,neg_one_sq,one_mul] using pass

/-- The product character on two distinct indices still has a nontrivial
odd squarefree modulus, bounded by the original product of moduli. -/
theorem pair {d₁ d₂ a b : ℕ} (cop : d₁.Coprime d₂)
    (ha : a%4 = 3) (da : a ∣ d₁) (sa : Squarefree a)
    (hb : b%4 = 3) (db : b ∣ d₂) (sb : Squarefree b) :
    a.Coprime b ∧ Squarefree (a*b) ∧ a*b ≠ 1 ∧ a*b ∣ d₁*d₂ ∧ Odd (a*b) := by
  have co := Nat.Coprime.of_dvd da db cop
  have lower : 3*3 ≤ a*b := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨co,(Nat.squarefree_mul co).mpr ⟨sa,sb⟩,by omega,Nat.mul_dvd_mul da db,
    (Nat.odd_iff.mpr (by omega : a%2=1)).mul (Nat.odd_iff.mpr (by omega : b%2=1))⟩

/-- The same reduced family works for all progressions. No factorization
of the original moduli is needed by the actual search. -/
theorem family {k : ℕ} (D : Fin k → ℕ) (three : ∀ i, D i % 4 = 3)
    (cop : Pairwise fun i j => (D i).Coprime (D j)) :
    ∃ A : Fin k → ℕ, (∀ i, A i % 4 = 3) ∧ (∀ i, A i ∣ D i) ∧
      (∀ i, Squarefree (A i)) ∧ (Pairwise fun i j => (A i).Coprime (A j)) ∧
      ∀ first step len, hits D first step len ⊆ hits A first step len := by
  classical
  choose A residue dv sf keep using fun i => kernel (three i)
  refine ⟨A,residue,dv,sf,fun i j ne => Nat.Coprime.of_dvd (dv i) (dv j) (cop ne),?_⟩
  intro first step len x hx
  obtain ⟨inside,all⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨inside,fun i => keep i _ (all i)⟩

end PrimeFactors.SquarefreeCharacter
