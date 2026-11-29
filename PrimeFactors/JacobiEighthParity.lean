import PrimeFactors.FractionalNonunitPrefix
import PrimeFactors.QuadraticClassEight
import PrimeFactors.EighthClassNumberTransform

/-! # The parity of the first eighth of a quadratic character

On a product of two distinct odd primes congruent to one modulo eight,
the parity of a single incomplete Jacobi sum decides whether two is a
square. The parity proof uses only the zero positions of the character.
-/

namespace PrimeFactors.JacobiEighthParity

open Finset FractionalNonunitPrefix
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

/-- Sum of the actual Jacobi symbol on positions 1 through L, inclusive. -/
noncomputable def characterSum (N L : ℕ) : ℤ := ∑ t ∈ Ioc 0 L, jacobiSym t N

private theorem symbol_parity {N : ℕ} (pos : N≠0) (t : ℕ) :
    (jacobiSym t N:ZMod 2) + (if ¬t.Coprime N then 1 else 0) = 1 := by
  have eq : Int.gcd (t:ℤ) (N:ℤ)=t.gcd N := by simp [Int.gcd_eq_natAbs]
  by_cases unit : t.Coprime N
  · rw [if_neg (not_not.mpr unit),add_zero]
    rcases jacobiSym.eq_one_or_neg_one (eq.trans unit) with h|h <;> rw [h] <;> decide
  · rw [if_pos unit,(jacobiSym.eq_zero_iff.mpr ⟨pos,fun h => unit (eq.symm.trans h)⟩)]
    decide

/-- A sign has odd parity exactly at a coprime position. -/
theorem parity {N : ℕ} (pos : N≠0) (L : ℕ) :
    (characterSum N L:ZMod 2)+((nonunits N L).card:ZMod 2)=(L:ZMod 2) := by
  have h := sum_congr (s₁:=Ioc 0 L) (s₂:=Ioc 0 L) rfl (fun t _ => symbol_parity pos t)
  rw [sum_add_distrib] at h
  simp only [sum_boole] at h
  simpa [characterSum,FractionalNonunitPrefix.nonunits] using h

/-- The identity works for every denominator greater than one. The two
quotients involving the primes are on the proof side only. -/
theorem quotients {p q m : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (proper : 1<m) :
    (characterSum (p*q) (p*q/m):ZMod 2)+((p/m+q/m:ℕ):ZMod 2)=((p*q/m:ℕ):ZMod 2) := by
  rw [←quotient_sum pp qp ne proper]
  exact parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) _

private theorem modulo_pair (p q : ℕ) (one : (p*q)%8=1) :
    (p*q/8)%2=(p/8+q/8)%2 ↔ (p%8=1 ∨ p%8=7) ∧ (q%8=1 ∨ q%8=7) := by
  let x : Fin 16 := ⟨p%16,Nat.mod_lt _ (by decide)⟩
  let y : Fin 16 := ⟨q%16,Nat.mod_lt _ (by decide)⟩
  have px : p ≡ x.val [MOD 16] := Nat.mod_modEq _ _ |>.symm
  have qy : q ≡ y.val [MOD 16] := Nat.mod_modEq _ _ |>.symm
  have prod := px.mul qy
  have r8 : (x.val*y.val)%8=1 := (show (x.val*y.val)%8=(p*q)%8 from (prod.of_dvd (by decide : 8∣16)).symm).trans one
  have tab : ∀ a b : Fin 16, (a.val*b.val)%8=1 →
      ((a.val*b.val/8)%2=(a.val/8+b.val/8)%2 ↔
        (a.val%8=1 ∨ a.val%8=7) ∧ (b.val%8=1 ∨ b.val%8=7)) := by decide +kernel
  have t := tab x y r8
  change (p*q)%16=(x.val*y.val)%16 at prod
  change p%16=x.val%16 at px
  change q%16=y.val%16 at qy
  omega

/-- Even character excess on this interval is equivalent to +2 being a
square modulo the product. No class-number hypothesis enters the proof. -/
theorem even_iff_two {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    (characterSum (p*q) (p*q/8):ZMod 2)=0 ↔ IsSquare (2:ZMod (p*q)) := by
  have h := quotients (m:=8) pp qp ne (by decide)
  rw [PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo,← modulo_pair p q one]
  constructor
  · intro z
    rw [z,zero_add] at h
    exact (ZMod.natCast_eq_natCast_iff ..).mp h.symm
  · intro same
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (show p*q/8 ≡ p/8+q/8 [MOD 2] from same)] at h
    exact add_right_cancel (h.trans (zero_add _).symm)

/-- The same criterion follows from divisibility of the *sum* of two
ordinary imaginary quadratic class numbers. Its only external inputs are
the two standard finite Dirichlet formulas for those particular fields. -/
theorem class_sum {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (one : (p*q)%8=1)
    (classFormula : EighthClassNumberTransform.PeriodInput (p*q)
      (QuadraticClassEight.classNumber false (p*q)) (QuadraticClassEight.classNumber true (p*q))) :
    8 ∣ QuadraticClassEight.classNumber false (p*q)+QuadraticClassEight.classNumber true (p*q) ↔
      IsSquare (2:ZMod (p*q)) := by
  rw [←even_iff_two pp qp ne po qo one,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have large : 1<p*q := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have eq := EighthClassNumberTransform.from_periods large one sf classFormula
  rw [EighthClassNumberTransform.eighth_eq_Ioc] at eq
  change _=4*characterSum (p*q) (p*q/8) at eq
  omega

set_option exponentiation.threshold 4096 in
/-- A literal full-width eighth-prefix sum includes at least 2^2044 terms.
The very first zero is at the smaller prime for an ordered prime pair. -/
theorem full_size {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (order : p<q)
    (big : 2^2047≤p*q) (qwidth : 2^1023≤q) :
    2^2044≤p*q/8 ∧ p*2^1020≤p*q/8 ∧ (nonunits (p*q) (p*q/8)).Nonempty := by
  have huge : 2^2044≤p*q/8 := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr (by simpa using big)
  have scale : p*2^1020≤p*q/8 := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left p qwidth)
  exact ⟨huge,scale,(first pp qp order).mpr ((Nat.le_mul_of_pos_right p (by positivity)).trans scale)⟩

end PrimeFactors.JacobiEighthParity
