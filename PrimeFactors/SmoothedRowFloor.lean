import PrimeFactors.SmoothedCharacterWindow

/-! Limit on pruning by the numerical majorant in `SmoothedCharacterWindow.row`.
A lower bound on that expression says nothing about the actual number of hits. -/
namespace PrimeFactors.SmoothedCharacterWindow
open Finset CharacterWindowMoment

/-- Numerator on the right of `row`, before division by the square of k+1. -/
noncomputable def budget {k : ℕ} (r : Fin k → ℕ) (A C : ℕ) : ℤ :=
  (1+(k:ℤ))*A + C*(2*(∑ i, (r i:ℤ)) +
    (∑ i, (r i:ℤ))^2 - ∑ i, (r i:ℤ)^2)

/-- Positive length forces C ≥ 2 for every legal rectangle, so the charge
for all correlations alone gives a lower bound independent of length. -/
theorem budget_floor {k len A B C L : ℕ} (r : Fin k → ℕ)
    (pos : 0 < len) (pad : len+B ≤ A) (fit : A ≤ C^2*B)
    (charge : (L:ℤ)*(1+(k:ℤ))^2 ≤
      2*(2*(∑ i, (r i:ℤ)) + (∑ i, (r i:ℤ))^2 - ∑ i, (r i:ℤ)^2)) :
    (L:ℤ)*(1+(k:ℤ))^2 ≤ budget r A C := by
  have two : 2 ≤ C := by
    by_contra! h
    have hc : C = 0 ∨ C = 1 := by omega
    rcases hc with rfl|rfl <;> simp at fit <;> omega
  have two' : (2:ℤ) ≤ C := by exact_mod_cast two
  unfold budget
  refine charge.trans (le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_right two' ?_))
  by_contra! h
  have nonneg : 0 ≤ (L:ℤ)*(1+(k:ℤ))^2 := by positivity
  omega

/-- Every subset with at least two tests pays at least 4/9 times
the smallest product of two distinct radii, even after normalization. -/
theorem pair_floor {k len A B C L P : ℕ} (r : Fin k → ℕ)
    (many : 2 ≤ k) (pos : 0 < len) (pad : len+B ≤ A) (fit : A ≤ C^2*B)
    (pair : ∀ i j, i ≠ j → P ≤ r i*r j) (price : 9*L ≤ 4*P) :
    (L:ℤ)*(1+(k:ℤ))^2 ≤ budget r A C := by
  have kk : (2:ℤ) ≤ k := by exact_mod_cast many
  have low : (k:ℤ)*(k-1:ℤ)*P ≤ ∑ i, ∑ j ∈ univ.erase i, (r i:ℤ)*r j := by
    have h : (∑ i : Fin k, ∑ _j ∈ univ.erase i, (P:ℤ)) ≤
        ∑ i, ∑ j ∈ univ.erase i, (r i:ℤ)*r j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
      exact_mod_cast pair i j (ne_of_mem_erase hj).symm
    simpa [card_erase_of_mem, Nat.cast_sub (show 1 ≤ k by omega), mul_assoc] using h
  have price' : 9*(L:ℤ) ≤ 4*P := by exact_mod_cast price
  have coeff : 4*(1+(k:ℤ))^2 ≤ 18*k*(k-1:ℤ) := by
    nlinarith only [mul_nonneg (show (0:ℤ) ≤ 7*k+1 by positivity) (sub_nonneg.mpr kk)]
  have first := mul_le_mul_of_nonneg_right price' (sq_nonneg (1+(k:ℤ)))
  have second := mul_le_mul_of_nonneg_right coeff (show (0:ℤ) ≤ P by positivity)
  apply budget_floor r pos pad fit
  rw [square_sum k (fun i => (r i:ℤ))]
  have spos : 0 ≤ ∑ i, (r i:ℤ) := by positivity
  linarith only [first, second, low, spos]

/-- It suffices to check a minimum and a minimum off one designated index.
The injection may be chosen separately for every block. -/
theorem subset_floor {n k len A B C L lo hi : ℕ} (r : Fin n → ℕ) (pivot : Fin n)
    (small : ∀ i, lo ≤ r i) (other : ∀ i, i ≠ pivot → hi ≤ r i)
    (pick : Fin k ↪ Fin n) (many : 2 ≤ k) (pos : 0 < len)
    (pad : len+B ≤ A) (fit : A ≤ C^2*B) (price : 9*L ≤ 4*(lo*hi)) :
    (L:ℤ)*(1+(k:ℤ))^2 ≤ budget (fun i => r (pick i)) A C := by
  apply pair_floor _ many pos pad fit _ price
  intro i j ne
  by_cases h : pick j = pivot
  · have off : pick i ≠ pivot := fun e => ne (pick.injective (e.trans h.symm))
    rw [mul_comm lo]
    exact Nat.mul_le_mul (other _ off) (small _)
  exact Nat.mul_le_mul (small _) (other _ h)

/-- A single test still pays at least its own radius. -/
theorem singleton_floor {len A B C L : ℕ} (r : Fin 1 → ℕ)
    (pos : 0 < len) (pad : len+B ≤ A) (fit : A ≤ C^2*B) (small : L ≤ r 0) :
    (L:ℤ)*(1+(1:ℤ))^2 ≤ budget r A C := by
  apply budget_floor r pos pad fit
  simp only [Fin.sum_univ_one, Nat.cast_one]
  linarith only [(Nat.cast_le (α:=ℤ)).mpr small]

end PrimeFactors.SmoothedCharacterWindow
