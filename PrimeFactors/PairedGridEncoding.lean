import PrimeFactors.EvenMomentNewtonReadings
import PrimeFactors.PairedMomentRecurrence

/-! # A finite encoding for two sequences of even-order readings

The two degree-seven recurrences extend the initial seven pairs. To encode
those pairs, the sum and difference are divided by four. The sum can then
be stored to one fewer bit after transferring its rounding error to the
difference. -/

namespace PrimeFactors.PairedGridEncoding

open Finset PeriodicMomentCongruence QuadraticMomentPolynomial EvenMomentFactorialBounds
open EvenMomentNewtonReadings PairedMomentRecurrence
open private PrimeFactors.PairedMomentRecurrence.monic_row from PrimeFactors.PairedMomentRecurrence

/-- Coefficient in the monic triangular transform of the initial samples. -/
noncomputable def row (a : ℤ) (X : ℕ → ℚ) (r : ℕ) : ℚ := shifted (grid a 16 r) X 0

private theorem row_eq (a : ℤ) (X : ℕ → ℚ) (r : ℕ) :
    row a X r = (∑ i : Fin r, ((grid a 16 r).coeff i : ℚ) * X i) + X r := by
  rw [row, PrimeFactors.PairedMomentRecurrence.monic_row (monic_grid ..) (degree_grid ..)]
  simp only [Nat.zero_add, add_left_inj]
  exact (Fin.sum_univ_eq_sum_range (fun i => ((grid a 16 r).coeff i : ℚ) * X i) r).symm

/-- Recover earlier samples from the successive monic polynomial readings. -/
noncomputable def unfoldRows (a : ℤ) (c : ℕ → ℚ) (r : ℕ) : ℚ :=
  c r - ∑ i : Fin r, ((grid a 16 r).coeff i : ℚ) * unfoldRows a c i
termination_by r
decreasing_by exact i.isLt

abbrev Words (k : ℕ) := Code k 7 (bits 4)
abbrev Word := Words 30 × Words 31

/-- The scaled digits give exact rational lifts for the seven stored samples. -/
noncomputable def seeds {k : ℕ} (a : ℤ) (w : Words k) : ℕ → ℚ :=
  unfoldRows a (fun r => if h : r < 7 then (2 : ℚ)^(bits 4 r) * (w ⟨r,h⟩).val else 0)

private theorem seeds_eq {k r : ℕ} (a : ℤ) (w : Words k) (small : r < 7) :
    seeds a w r = (2 : ℚ)^(bits 4 r) * (w ⟨r,small⟩).val -
      ∑ i : Fin r, ((grid a 16 r).coeff i : ℚ) * seeds a w i := by
  change unfoldRows a _ r = _
  rw [unfoldRows, dif_pos small]
  rfl

private theorem times_int {k : ℕ} {x : ℚ} (member : x ∈ multiples k) (u : ℤ) :
    (u : ℚ) * x ∈ multiples k := by simpa only [zsmul_eq_mul] using (multiples k).zsmul_mem member u

private theorem row_near {k r : ℕ} {X Y : ℕ → ℚ} (a : ℤ)
    (small : ∀ i ≤ r, X i - Y i ∈ multiples k) :
    row a X r - row a Y r ∈ multiples k := by
  rw [row, row, ← shifted_sub]
  apply (multiples k).sum_mem
  intro i hi
  have bound := Polynomial.le_natDegree_of_mem_supp i hi
  rw [degree_grid] at bound
  simpa only [Pi.sub_apply, zero_add] using times_int (small i bound) ((grid a 16 r).coeff i)

private theorem encode_rows {k : ℕ} {X : ℕ → ℚ} (a : ℤ)
    (bound : ∀ r < 7, row a X r ∈ multiples (bits 4 r)) :
    ∃ w : Words k, ∀ r < 7, X r - seeds a w r ∈ multiples k := by
  classical
  choose word hw using fun i : Fin 7 => scaled_digit (k:=k) (bound i i.isLt)
  refine ⟨word, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro small
    have rowOff := hw ⟨r,small⟩
    change row a X r - (2:ℚ)^(bits 4 r) * (word ⟨r,small⟩).val ∈ multiples k at rowOff
    rw [row_eq] at rowOff
    have prev : ∑ i : Fin r, ((grid a 16 r).coeff i : ℚ) * (X i - seeds a word i) ∈ multiples k := by
      exact (multiples k).sum_mem fun i _ => times_int (ih i i.isLt (i.isLt.trans small)) _
    have dif := (multiples k).sub_mem rowOff prev
    simp only [mul_sub, sum_sub_distrib] at dif
    rw [seeds_eq a word small]
    convert dif using 1
    ring

private theorem coefficients_below {r : ℕ} (hr : r < 7) : bits 4 r ≤ 30 := by
  simp only [bits, DifferenceLane.factorial_bits]
  omega

private theorem row_quarter (a : ℤ) (X : ℕ → ℚ) (r : ℕ) :
    row a (fun t => X t / 4) r = row a X r / 4 := by
  simp only [row, shifted, Finset.sum_div, mul_div_assoc]

private theorem divide_four {k : ℕ} {x : ℚ} (member : x ∈ multiples (k+2)) :
    x / 4 ∈ multiples k := by
  obtain ⟨z,w,odd,eq⟩ := member
  refine ⟨z,w,odd,?_⟩
  simp only [sub_zero, pow_add] at eq ⊢
  linear_combination (1/4 : ℚ) * eq

private theorem double {k : ℕ} {x : ℚ} (member : x ∈ multiples k) :
    2 * x ∈ multiples (k+1) := by
  obtain ⟨z,w,odd,eq⟩ := member
  refine ⟨z,w,odd,?_⟩
  simp only [sub_zero, pow_succ] at eq ⊢
  linear_combination 2 * eq

/-- The seven original pairs are read at output precision from one word. -/
def Represents (w : Word) (F G : ℕ → ℚ) : Prop :=
  ∀ t < 7, F t - 2 * (seeds 1 w.1 t + seeds 9 w.2 t) ∈ multiples 32 ∧
    G t - 2 * (seeds 1 w.1 t - seeds 9 w.2 t) ∈ multiples 32

/-- The weaker rounding of the first mask can be absorbed into the second
mask, because no grid coefficient on these seven seeds requires 30 bits. -/
theorem encode (F G : ℕ → ℚ)
    (plus : ∀ r < 7, row 1 (F+G) r ∈ multiples (bits 4 r + 2))
    (minus : ∀ r < 7, row 9 (F-G) r ∈ multiples (bits 4 r + 2)) :
    ∃ w : Word, Represents w F G := by
  let A (t : ℕ) := (F t + G t)/4
  let B (t : ℕ) := (F t - G t)/4
  have ca (r : ℕ) (hr : r < 7) : row 1 A r ∈ multiples (bits 4 r) := by
    change row 1 (fun t => (F+G) t/4) r ∈ _
    rw [row_quarter]
    exact divide_four (plus r hr)
  have cb (r : ℕ) (hr : r < 7) : row 9 B r ∈ multiples (bits 4 r) := by
    change row 9 (fun t => (F-G) t/4) r ∈ _
    rw [row_quarter]
    exact divide_four (minus r hr)
  obtain ⟨wa, ha⟩ := encode_rows (k:=30) 1 ca
  let A0 := seeds 1 wa
  let corrected := B + (A - A0)
  have good (r : ℕ) (hr : r < 7) : row 9 corrected r ∈ multiples (bits 4 r) := by
    have ha30 := row_near (k:=30) (X:=A) (Y:=A0) 9 (fun i h => ha i (h.trans_lt hr))
    rw [row, row] at ha30
    change shifted _ (B + (A - A0)) _ ∈ _
    rw [shifted_add, shifted_sub]
    exact (multiples _).add_mem (cb r hr) (lower (coefficients_below hr) ha30)
  obtain ⟨wb, hb⟩ := encode_rows (k:=31) 9 good
  refine ⟨(wa,wb), ?_⟩
  intro t ht
  have b := double (hb t ht)
  change 2*(B t+(A t-A0 t)-seeds 9 wb t) ∈ multiples 32 at b
  have a := double (double (ha t ht))
  change 2*(2*(A t-A0 t)) ∈ multiples 32 at a
  dsimp only [A,B,A0] at a b
  constructor
  · convert b using 1
    dsimp only
    ring
  · convert (multiples 32).sub_mem a b using 1
    dsimp only
    ring

/-- A common word and the signed recurrences identify all residues of
both original sequences. -/
theorem determines {w : Word} {F G F' G' : ℕ → ℚ}
    (first : Recurs (grid 1 16 7) (grid 9 16 7) 32 F G)
    (second : Recurs (grid 1 16 7) (grid 9 16 7) 32 F' G')
    (one : Represents w F G) (two : Represents w F' G') (t : ℕ) :
    F t - F' t ∈ multiples 32 ∧ G t - G' t ∈ multiples 32 := by
  apply seven_pairs first second _ t
  intro i hi
  obtain ⟨a,b⟩ := one i hi
  obtain ⟨c,d⟩ := two i hi
  exact ⟨by simpa only [sub_sub_sub_cancel_right] using (multiples 32).sub_mem a c,
    by simpa only [sub_sub_sub_cancel_right] using (multiples 32).sub_mem b d⟩

/-- Storage cost of the two tuples of scaled grid coefficients. -/
theorem word_count :
    Fintype.card (Words 30) = 2^114 ∧ Fintype.card (Words 31) = 2^121 ∧
      Fintype.card Word = 2^235 := by
  have cardinal (k : ℕ) := code_card k 7 (bits 4)
  change Fintype.card (Words 30) = 2^114 ∧ Fintype.card (Words 31) = 2^121 ∧
      Fintype.card (Words 30 × Words 31) = 2^235
  rw [Fintype.card_prod, cardinal 30, cardinal 31]
  norm_num [sum_range_succ, bits, DifferenceLane.factorial_bits, Nat.digits_of_two_le_of_pos]

end PrimeFactors.PairedGridEncoding
