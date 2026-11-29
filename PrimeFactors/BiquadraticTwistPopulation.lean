import PrimeFactors.BiquadraticRankTwists
import PrimeFactors.FixedWidthSquareDecisionWheel

/-! # Equal twisted ranks with both square answers at full width

In each unit class modulo 9240 congruent to one modulo eight, the two
populations have the same rank formula on every admitted multiplier.
The domain requires coprimality with the individual product. The rank input
is the odd squarefree genus law of Fouvry and Koymans. The population
input is the explicit progression estimate of Bennett, Martin, O'Bryant
and Rechnitzer, in the forms stated in the imported modules.
-/

namespace PrimeFactors.BiquadraticTwistPopulation

open DyadicSquareDecisionReadout FixedWidthSquareDecisionWheel SelectedSquareClassRank
open SingleSquareSumModSixteen

/-- The rank of every admissible twist is a specified function of the
multiplier alone. -/
def CommonRanks (N : ℕ) : Prop :=
  ∀ m : ℕ, Odd m → Squarefree m → m.Coprime N →
    fieldTwoRank (m*N) = 2*omegaOne m + omegaThree m + 1 - (if fivePresent m then 1 else 0)

/-- On the common domain of two products, the ranks coincide for each twist. -/
theorem equal_ranks {N M m : ℕ} (left : CommonRanks N) (right : CommonRanks M)
    (odd : Odd m) (free : Squarefree m) (copN : m.Coprime N) (copM : m.Coprime M) :
    fieldTwoRank (m*N) = fieldTwoRank (m*M) :=
  (left m odd free copN).trans (right m odd free copM).symm

/-- In the negative first branch the two prime residues are either both
three or both seven modulo eight. Either choice gives the same twist ranks. -/
theorem common_ranks {p q : ℕ} {s : Bool} (genus : GenusRankInput)
    (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (po : p ≠ 2) (qo : q ≠ 2)
    (one : (p*q)%8 = 1) (answers : Answers (p*q) false s) : CommonRanks (p*q) := by
  have classes := selected_classes pp qp ne po qo answers
  have inert : p%4 = 3 ∧ q%4 = 3 := by
    cases s <;> simp [representative, companion, one] at classes <;> omega
  intro m odd free cop
  exact BiquadraticRankTwists.rank genus odd free pp qp ne inert.1 inert.2 cop

/-- Data certified for each distinct product in the population. The prime
windows give 1024-bit factors with 14/13 < q/p < 5/4 by `sizes`. -/
structure ProductInfo (r : ℕ) (s : Bool) (N : ℕ) : Prop where
  residue : N ≡ r [MOD 9240]
  width : 2^2047 ≤ N ∧ N < 2^2048
  factors : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Windows (2^1020) p q ∧ N = p*q
  minusOne : ¬IsSquare (-1 : ZMod N)
  plusTwo : s = true ↔ IsSquare (2 : ZMod N)
  ranks : CommonRanks N

private theorem one_mod_eight {N r : ℕ} (residue : N ≡ r [MOD 9240]) (one : r%8 = 1) :
    N%8 = 1 := (show N%8 = r%8 from residue.of_dvd (by decide)).trans one

/-- The two counted sets are disjoint, independently of the population
estimate or class-group formula. -/
theorem outcomes_disjoint {r : ℕ} (one : r%8 = 1) :
    Disjoint (fullProducts r false false) (fullProducts r false true) := by
  classical
  apply Finset.disjoint_left.mpr
  intro N no yes
  rw [fullProducts, Finset.mem_filter] at no yes
  have h8 := one_mod_eight no.2.1 one
  exact Bool.noConfusion ((no.2.2.1.2 h8).mpr ((yes.2.2.1.2 h8).mp rfl))

set_option exponentiation.threshold 4096 in
/-- For each prescribed answer about +2 there are more than 2^1998
distinct products with this answer, the same public wheel residue, a
negative answer for −1, and the same rank formula on all coprime twists. -/
theorem full_population (genus : GenusRankInput) (bm : PrimeResidueRealization.BMOR)
    {r : ℕ} (unit : r.Coprime 9240) (one : r%8 = 1) (s : Bool) :
    2^1998 < (fullProducts r false s).card ∧
      ∀ N ∈ fullProducts r false s, ProductInfo r s N := by
  classical
  refine ⟨FixedWidthSquareDecisionWheel.full_population bm unit false s, ?_⟩
  intro N mem
  rw [fullProducts, Finset.mem_filter] at mem
  obtain ⟨_, residue, answers, p, q, pp, qp, win, rfl⟩ := mem
  have h8 := one_mod_eight residue one
  have h4 : (p*q)%4 = 1 := by omega
  have negative : ¬SquareAnswer (p*q) := fun yes => Bool.noConfusion (answers.1.mpr yes)
  have bound := sizes win
  have pq : p < q := bound.2.1
  have po : p ≠ 2 := by rintro rfl; omega
  have qo : q ≠ 2 := by rintro rfl; omega
  exact {
    residue := residue
    width := ⟨bound.2.2.2.1, bound.2.2.2.2.1⟩
    factors := ⟨p, q, pp, qp, win, rfl⟩
    minusOne := by simpa [SquareAnswer, radicand, h4] using negative
    plusTwo := answers.2 h8
    ranks := common_ranks genus pp qp pq.ne po qo h8 answers
  }

end PrimeFactors.BiquadraticTwistPopulation
