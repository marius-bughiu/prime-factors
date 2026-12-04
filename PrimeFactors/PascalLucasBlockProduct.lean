import Mathlib.Data.Nat.Digits
import PrimeFactors.ShortPascalRow

/-! Lucas's theorem turns the indicator polynomial of the nonzero columns
of any Pascal row into a product of short geometric sums. -/
namespace PrimeFactors.PascalLucasBlockProduct

open Finset

/-- Columns of row m whose binomial coefficients survive modulo p. -/
noncomputable def selected (p m : ℕ) : Finset ℕ :=
  (range (m + 1)).filter fun j => ¬p ∣ m.choose j

theorem mem_selected {p m j : ℕ} : j ∈ selected p m ↔ ¬p ∣ m.choose j := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro nonzero
    have low : j ≤ m := le_of_not_gt fun h => nonzero (Nat.choose_eq_zero_of_lt h ▸ dvd_zero p)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), nonzero⟩

/-- Split the column into its least digit and its remaining digits. -/
theorem digit {p m j : ℕ} (hp : p.Prime) :
    j ∈ selected p m ↔ j % p ≤ m % p ∧ j / p ∈ selected p (m / p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have congr := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := j)
  rw [mem_selected, mem_selected, congr.dvd_iff (dvd_refl _), hp.dvd_mul, not_or]
  refine and_congr_left' ?_
  constructor
  · intro keep
    exact le_of_not_gt fun h => keep (Nat.choose_eq_zero_of_lt h ▸ dvd_zero p)
  · exact ShortPascalRow.prime_above_row hp (Nat.mod_lt _ hp.pos)

variable {R : Type*} [CommSemiring R]

/-- Geometric sum of length n, evaluated at y. -/
noncomputable def G (n : ℕ) (y : R) : R := ∑ j ∈ range n, y ^ j

/-- Block indicator polynomial evaluated at y. Taking y=X gives a polynomial. -/
noncomputable def F (p m : ℕ) (y : R) : R := ∑ j ∈ selected p m, y ^ j

theorem zero {p : ℕ} (hp : p.Prime) (y : R) : F p 0 y = 1 := by
  simp [F, selected, filter_singleton, hp.not_dvd_one]

/-- Each upper column supports exactly the independent choices of the lowest digit. -/
theorem step {p : ℕ} (hp : p.Prime) (m : ℕ) (y : R) :
    F p m y = G (m % p + 1) y * F p (m / p) (y ^ p) := by
  let S := range (m % p + 1) ×ˢ selected p (m / p)
  have rearrange : F p m y = ∑ z ∈ S, y ^ (z.1 + p*z.2) := by
    unfold F
    apply sum_bij' (fun j _ => (j % p, j / p)) (fun z _ => z.1 + p*z.2)
    · intro j hj
      obtain ⟨low, high⟩ := (digit hp).mp hj
      exact mem_product.mpr ⟨mem_range.mpr (by omega), high⟩
    · rintro ⟨u,v⟩ hz
      obtain ⟨low, high⟩ := mem_product.mp hz
      have lu : u ≤ m % p := Nat.le_of_lt_succ (mem_range.mp low)
      have up := lu.trans_lt (Nat.mod_lt _ hp.pos)
      apply (digit hp).mpr
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt up, Nat.add_mul_div_left _ _ hp.pos,
        Nat.div_eq_of_lt up, zero_add]
      exact ⟨lu, high⟩
    · exact fun j _ => Nat.mod_add_div j p
    · rintro ⟨u,v⟩ hz
      have lu : u ≤ m % p := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).1)
      have up := lu.trans_lt (Nat.mod_lt _ hp.pos)
      apply Prod.ext
      · exact (Nat.add_mul_mod_self_left u p v).trans (Nat.mod_eq_of_lt up)
      · exact (Nat.add_mul_div_left u v hp.pos).trans (by rw [Nat.div_eq_of_lt up, zero_add])
    · intro j _
      rw [Nat.mod_add_div]
  rw [rearrange, G, F]
  dsimp only [S]
  rw [sum_product]
  simp only [Finset.sum_mul, Finset.mul_sum, pow_add, pow_mul]
  exact sum_comm

/-- For any digit width containing m, the i-th factor uses the i-th digit
and the i-th place value. This identity holds in every characteristic. -/
theorem product {p : ℕ} (hp : p.Prime) (L m : ℕ) (wide : m < p^L) (y : R) :
    F p m y = ∏ i ∈ range L, G ((m / p^i) % p + 1) (y ^ (p^i)) := by
  induction L generalizing m y with
  | zero =>
    have mz : m = 0 := by simpa using wide
    simp [mz, zero hp]
  | succ L ih =>
    have hi : m / p < p^L := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [←pow_succ])
    rw [step hp m y, ih _ hi, prod_range_succ']
    simp only [pow_zero, Nat.div_one, pow_one]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, ←pow_mul, ←pow_succ']

@[simp] theorem at_one (p m : ℕ) : F p m (1 : R) = (selected p m).card := by simp [F]

@[simp] theorem geometric_one (n : ℕ) : G n (1 : R) = n := by simp [G]

/-- Number of surviving columns, as an integer, independent of the coefficient semiring. -/
theorem count {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (selected p m).card = ((p.digits m).map (fun d => d + 1)).prod := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases zero_row : m = 0
    · simp [zero_row, selected, filter_singleton, hp.not_dvd_one]
    · have pos := Nat.pos_of_ne_zero zero_row
      have recur := step hp m (1 : ℕ)
      simpa only [one_pow, at_one, geometric_one, Nat.cast_id, Nat.digits_def' hp.one_lt pos,
        List.map_cons, List.prod_cons, ← ih _ (Nat.div_lt_self pos hp.one_lt)] using recur

end PrimeFactors.PascalLucasBlockProduct
