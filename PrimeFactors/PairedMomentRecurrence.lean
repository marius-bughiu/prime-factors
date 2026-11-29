import PrimeFactors.EvenMomentFactorialBounds
import PrimeFactors.QuadraticMomentPolynomial

/-! # Reading two rational recurrences from pairs at the reported precision

Two monic integer polynomials of the same degree can act on the sum and
difference of two sequences. If their coefficients agree modulo two, the
updates on the original sequences have integer coefficients. -/

namespace PrimeFactors.PairedMomentRecurrence

open Finset Polynomial PeriodicMomentCongruence QuadraticMomentPolynomial

/-- The signed recurrences are supplied with one bit more than the output. -/
def Recurs (P Q : Polynomial ℤ) (k : ℕ) (F G : ℕ → ℚ) : Prop :=
  ∀ v, shifted P (F + G) v ∈ multiples (k + 1) ∧ shifted Q (F - G) v ∈ multiples (k + 1)

/-- Integral diagonal and off-diagonal coefficients of the update matrix. -/
def diagonal (p q : ℤ) : ℤ := (p + q) / 2

def offDiagonal (p q : ℤ) : ℤ := (p - q) / 2

/-- Update the first branch using the previous d readings of both branches.
Interchanging F and G gives the second output. -/
noncomputable def advance (P Q : Polynomial ℤ) (d : ℕ) (F G : ℕ → ℚ) (v : ℕ) : ℚ :=
  -(∑ i ∈ range d, ((diagonal (P.coeff i) (Q.coeff i) : ℚ) * F (v + i) +
    (offDiagonal (P.coeff i) (Q.coeff i) : ℚ) * G (v + i)))

private theorem monic_row {P : Polynomial ℤ} {d : ℕ} (hm : P.Monic) (hd : P.natDegree = d)
    (F : ℕ → ℚ) (v : ℕ) :
    shifted P F v = (∑ i ∈ range d, (P.coeff i : ℚ) * F (v + i)) + F (v + d) := by
  change P.sum (fun i c => (c : ℚ) * F (v + i)) = _
  rw [P.sum_over_range (fun _ => by simp), hd, sum_range_succ,
      ← hd, hm.coeff_natDegree, Int.cast_one, one_mul]

private theorem combine {p q : ℤ} (parity : p % 2 = q % 2) (x y : ℚ) :
    2 * ((diagonal p q : ℚ) * x + (offDiagonal p q : ℚ) * y) =
        (p : ℚ) * (x + y) + (q : ℚ) * (x - y) := by
  have da : 2 * diagonal p q = p + q := by unfold diagonal; omega
  have off : 2 * offDiagonal p q = p - q := by unfold offDiagonal; omega
  have a : 2 * (diagonal p q : ℚ) = (p : ℚ) + q := by exact_mod_cast da
  have b : 2 * (offDiagonal p q : ℚ) = (p : ℚ) - q := by exact_mod_cast off
  linear_combination x * a + y * b

private theorem twice_error {P Q : Polynomial ℤ} {d : ℕ}
    (pMonic : P.Monic) (qMonic : Q.Monic) (dp : P.natDegree = d) (dq : Q.natDegree = d)
    (parity : ∀ i, P.coeff i % 2 = Q.coeff i % 2) (F G : ℕ → ℚ) (v : ℕ) :
    2 * (F (v + d) - advance P Q d F G v) =
      shifted P (F + G) v + shifted Q (F - G) v := by
  rw [monic_row pMonic dp, monic_row qMonic dq]
  simp only [advance, sub_neg_eq_add, Pi.add_apply, Pi.sub_apply]
  rw [mul_add, Finset.mul_sum]
  simp_rw [combine (parity _) _ _]
  rw [sum_add_distrib]
  ring

private theorem halve {k : ℕ} {x : ℚ} (h : 2 * x ∈ multiples (k + 1)) :
    x ∈ multiples k := by
  obtain ⟨z, w, odd, eq⟩ := h
  refine ⟨z, w, odd, ?_⟩
  simp only [sub_zero, pow_succ] at eq ⊢
  linear_combination (1/2 : ℚ) * eq

/-- Both original readings satisfy an explicit integral update, at output
precision k, from their paired signed recurrences at precision k+1. -/
theorem update {P Q : Polynomial ℤ} {d k : ℕ}
    (pMonic : P.Monic) (qMonic : Q.Monic) (dp : P.natDegree = d) (dq : Q.natDegree = d)
    (parity : ∀ i, P.coeff i % 2 = Q.coeff i % 2) {F G : ℕ → ℚ}
    (rec : Recurs P Q k F G) (v : ℕ) :
    F (v + d) - advance P Q d F G v ∈ multiples k ∧
    G (v + d) - advance P Q d G F v ∈ multiples k := by
  obtain ⟨plus, minus⟩ := rec v
  have flipped : shifted Q (G - F) v ∈ multiples (k + 1) := by
    rw [shifted_sub] at minus ⊢
    simpa only [neg_sub] using (multiples (k + 1)).neg_mem minus
  constructor
  · apply halve
    rw [twice_error pMonic qMonic dp dq parity]
    exact (multiples _).add_mem plus minus
  · apply halve
    rw [twice_error pMonic qMonic dp dq parity, add_comm G F]
    exact (multiples _).add_mem plus flipped

private theorem advance_congr {P Q : Polynomial ℤ} {d k v : ℕ} {F G F' G' : ℕ → ℚ}
    (earlier : ∀ i < d, F (v+i) - F' (v+i) ∈ multiples k ∧ G (v+i) - G' (v+i) ∈ multiples k) :
    advance P Q d F G v - advance P Q d F' G' v ∈ multiples k := by
  rw [advance, advance, neg_sub_neg, ← sum_sub_distrib]
  apply (multiples k).sum_mem
  intro i hi
  obtain ⟨hf, hg⟩ := earlier i (mem_range.mp hi)
  have a := (multiples k).zsmul_mem hf (diagonal (P.coeff i) (Q.coeff i))
  have b := (multiples k).zsmul_mem hg (offDiagonal (P.coeff i) (Q.coeff i))
  have h := (multiples k).neg_mem ((multiples k).add_mem a b)
  simp only [zsmul_eq_mul] at h
  convert h using 1
  ring

private theorem chain {k : ℕ} {a b x y : ℚ} (first : a - x ∈ multiples k)
    (mid : x - y ∈ multiples k) (last : b - y ∈ multiples k) : a - b ∈ multiples k := by
  convert (multiples k).sub_mem ((multiples k).add_mem first mid) last using 1
  ring

/-- For any two pairs obeying the signed recurrences, agreement on the
first d pairs at output precision forces agreement on all pairs. -/
theorem uniqueness {P Q : Polynomial ℤ} {d k : ℕ}
    (pMonic : P.Monic) (qMonic : Q.Monic) (dp : P.natDegree = d) (dq : Q.natDegree = d)
    (parity : ∀ i, P.coeff i % 2 = Q.coeff i % 2) {F G F' G' : ℕ → ℚ}
    (first : Recurs P Q k F G) (second : Recurs P Q k F' G')
    (samples : ∀ t < d, F t - F' t ∈ multiples k ∧ G t - G' t ∈ multiples k) (t : ℕ) :
    F t - F' t ∈ multiples k ∧ G t - G' t ∈ multiples k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < d
    · exact samples t small
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt small)
    have prev (i : ℕ) (hi : i < d) := ih (v + i) (by omega)
    have step1 := update pMonic qMonic dp dq parity first v
    have step2 := update pMonic qMonic dp dq parity second v
    exact ⟨chain step1.1 (advance_congr prev) step2.1,
      chain step1.2 (advance_congr (fun i hi => (prev i hi).symm)) step2.2⟩

open EvenMomentFactorialBounds

/-- The two entire grid polynomials agree coefficient by coefficient modulo two. -/
theorem grid_parity (d i : ℕ) : (grid 1 16 d).coeff i % 2 = (grid 9 16 d).coeff i % 2 := by
  have same : (grid 1 16 d).map (Int.castRingHom (ZMod 2)) =
      (grid 9 16 d).map (Int.castRingHom (ZMod 2)) := by
    simp only [grid, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      show (9 : ZMod 2) = 1 by decide]
  apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mp
  simpa only [coeff_map, Int.coe_castRingHom] using
    congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) same

/-- Seven pairs known modulo 2³² determine all later pairs for the two
signed degree-seven recurrences at precision 33. -/
theorem seven_pairs {F G F' G' : ℕ → ℚ}
    (first : Recurs (grid 1 16 7) (grid 9 16 7) 32 F G)
    (second : Recurs (grid 1 16 7) (grid 9 16 7) 32 F' G')
    (samples : ∀ t < 7, F t - F' t ∈ multiples 32 ∧ G t - G' t ∈ multiples 32) (t : ℕ) :
    F t - F' t ∈ multiples 32 ∧ G t - G' t ∈ multiples 32 :=
  uniqueness (monic_grid ..) (monic_grid ..) (degree_grid ..) (degree_grid ..)
    (grid_parity 7) first second samples t

/-- With only k+1 signed bits, an identical pulse of size 2^k in both
branches is invisible. Hence those bits alone cannot imply output
precision k+1, even given all samples strictly before the pulse. -/
theorem missing_bit (P Q : Polynomial ℤ) (k d : ℕ) :
    ∃ F : ℕ → ℚ, Recurs P Q k F F ∧ (∀ t < d, F t = 0) ∧ F d ∉ multiples (k+1) := by
  let F (t : ℕ) : ℚ := if t = d then 2^k else 0
  refine ⟨F, ?_, fun t h => if_neg (ne_of_lt h), ?_⟩
  · intro v
    constructor
    · apply (multiples _).sum_mem
      intro i _
      simp only [Pi.add_apply]
      by_cases eq : v + i = d
      · simp only [F, if_pos eq]
        convert of_dvd (k := k+1) (dvd_mul_right ((2:ℤ)^(k+1)) (P.coeff i)) using 1
        push_cast
        rw [pow_succ]
        ring
      · simpa [F, eq] using (multiples (k+1)).zero_mem
    · rw [sub_self]
      simpa [shifted] using (multiples (k+1)).zero_mem
  · dsimp [F]
    intro h
    have hq : NegativeEightMoments.Delta (k+1) (((2:ℤ)^k:ℤ):ℚ) ((0:ℤ):ℚ) := by simpa using h
    have div := NegativeEightSquareReading.delta_int.mp hq
    rw [sub_zero] at div
    have nd : (2:ℕ)^(k+1) ∣ (2:ℕ)^k := by exact_mod_cast div
    exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self k)))
      (Nat.le_of_dvd (by positivity) nd)

end PrimeFactors.PairedMomentRecurrence
