import PrimeFactors.QuadraticMomentPolynomial
import PrimeFactors.PairedGridEncoding
import PrimeFactors.BernoulliMomentReflection

/-! # Seven pairs of native readings at 32-bit precision

For the sum and difference, the squares in the row formula belong to
different residue classes modulo sixteen. Each class gives a monic
recurrence of degree seven which can be applied at any starting order. -/

namespace PrimeFactors.QuadraticMomentGridRecurrence

open NegativeEightTamePair PeriodicMomentCongruence QuadraticEvenMomentCongruences
open QuadraticMomentPolynomial EvenMomentFactorialBounds PairedMomentRecurrence

noncomputable section

private theorem weight_eq_grid (r v U : ℕ) (a R : ℤ) (c w : ℕ → ℤ) :
    weighted (grid a R r) U v c w=sumGrid U r v a R c w := by
  simp only [weighted,sumGrid,term,mul_assoc]

/-- The rth grid coefficient of either signed branch vanishes to precision
2+4r+v₂(r!). This includes the factor four for r=0. -/
theorem signed_grid {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (r v : ℕ) :
    let F:=values 4 N c4
    let G:=values 8 N c8
    shifted (grid 1 16 r) (F+G) v∈multiples (bits 4 r+2) ∧
    shifted (grid 9 16 r) (F-G) v∈multiples (bits 4 r+2) := by
  let k:=bits 4 r+3
  let w:=weightAt (2^k) N
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have cop := (Nat.coprime_two_right.mpr odd).pow_right k
  have prec : 3≤k := by dsimp [k]; omega
  have le : bits 4 r+2≤k := by dsimp [k]; omega
  have bounds := (grid_bounds prec r v w (fun _ lt _ => weightAt_neg cop one ns lt.le)).2.2
  rw [min_eq_right le] at bounds
  have sum := (masks one ns prec (grid 1 16 r) v).1
  have sub := (masks one ns prec (grid 9 16 r) v).2
  rw [weight_eq_grid] at sum sub
  exact ⟨remove_menu odd le sum bounds.1,remove_menu odd le sub bounds.2⟩

/-- Thirty-three bits on the two signed grids allow a thirty-two-bit
update of each original branch, with integral recurrence coefficients. -/
theorem recurs_32 {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) :
    Recurs (grid 1 16 7) (grid 9 16 7) 32 (values 4 N c4) (values 8 N c8) := by
  have enough : 33≤bits 4 7+2 := by
    rw [bits,DifferenceLane.factorial_bits]
    norm_num [Nat.digits_of_two_le_of_pos]
  intro v
  obtain ⟨hp,hm⟩ := signed_grid one ns 7 v
  exact ⟨lower enough hp,lower enough hm⟩

/-- Equality of the first seven pairs modulo 2^32 implies equality at
every even order. Each denominator has its own known pair of periods. -/
theorem all_orders_iff_seven {N M : ℕ} (oneN : N%8=1) (nsN : ¬IsSquare N)
    (oneM : M%8=1) (nsM : ¬IsSquare M) :
    (∀ t, values 4 N c4 t-values 4 M c4 t∈multiples 32 ∧
           values 8 N c8 t-values 8 M c8 t∈multiples 32) ↔
    ∀ t<7, values 4 N c4 t-values 4 M c4 t∈multiples 32 ∧
           values 8 N c8 t-values 8 M c8 t∈multiples 32 := by
  exact ⟨fun H t _ => H t,fun H => seven_pairs (recurs_32 oneN nsN) (recurs_32 oneM nsM) H⟩

/-- The same seven initial pairs determine every nonpositive integer order:
both odd-order sequences vanish identically. -/
theorem all_nonpositive {N M : ℕ} (oneN : N%8=1) (nsN : ¬IsSquare N)
    (oneM : M%8=1) (nsM : ¬IsSquare M)
    (same : ∀ t<7, values 4 N c4 t-values 4 M c4 t∈multiples 32 ∧
      values 8 N c8 t-values 8 M c8 t∈multiples 32) (m : ℕ) :
    PeriodicMomentRows.reading (4*N) (twist N c4) m-PeriodicMomentRows.reading (4*M) (twist M c4) m∈multiples 32 ∧
    PeriodicMomentRows.reading (8*N) (twist N c8) m-PeriodicMomentRows.reading (8*M) (twist M c8) m∈multiples 32 := by
  rcases Nat.even_or_odd m with ⟨t,eq⟩|⟨t,eq⟩
  · rw [show m=2*t by omega]
    exact (all_orders_iff_seven oneN nsN oneM nsM).mpr same t
  · rw [eq,(BernoulliMomentReflection.native oneN t).1,(BernoulliMomentReflection.native oneN t).2,
      (BernoulliMomentReflection.native oneM t).1,(BernoulliMomentReflection.native oneM t).2,sub_zero]
    exact ⟨(multiples 32).zero_mem,(multiples 32).zero_mem⟩

/-- The two actual sequences share a 235-bit code at 32-bit precision. -/
theorem encode_235 {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) :
    ∃ w : PairedGridEncoding.Word, PairedGridEncoding.Represents w (values 4 N c4) (values 8 N c8) :=
  PairedGridEncoding.encode _ _ (fun r _ => (signed_grid one ns r 0).1)
    (fun r _ => (signed_grid one ns r 0).2)

end

end PrimeFactors.QuadraticMomentGridRecurrence
