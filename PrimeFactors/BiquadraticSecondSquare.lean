import PrimeFactors.SelectedSquareClassRank
import Mathlib.NumberTheory.Padics.Hensel

/-! # A class-number parity test for the remaining square decision

For n ≡ 1 mod 8, a 2-adic square root of n splits the places above 2 in
the relative quadratic extension of ℚ(√2) or ℚ(√−2) by √n. Each odd prime
dividing squarefree n contributes one ramified prime plus one more if
the base radicand is a square at that prime. There is no archimedean
ramification. Both base fields have class number one, so conjugation acts
by inversion on ideal classes. The ambiguous class number formula then
gives the 2-rank by subtracting one and the base-two logarithm of the
unit norm index from the ramification count.

The two rank inputs below include the ramification and unit-index
specializations. For ℚ(√−2) the units are ±1. At an odd ramified prime,
−1 is a norm exactly when its residue is a square. At an inert base
prime the residue field has square cardinality and −1 is always a square.
The Hasse norm theorem for the cyclic extension combines the local tests.
For ℚ(√2) the additional fundamental unit is 1+√2. When at least one
prime divisor is 3 modulo 4, Azizi and Mouhib's Theorem 1(1) gives unit
index two if all split divisors are 1 modulo 4, and four otherwise.
The inputs remain explicit hypotheses. Lean proves the residue, rank,
class-number parity, and square-decision implications from them.

[Lemmermeyer, Theorem 1](https://arxiv.org/pdf/1309.1071#page=1).
[Azizi and Mouhib, Lemma 1 and Theorem 1](https://doi.org/10.1090/S0002-9947-01-02753-2).
-/

namespace PrimeFactors.BiquadraticSecondSquare

open SelectedSquareClassRank SingleSquareSumModSixteen
open scoped NumberField
open private PrimeFactors.SelectedSquareClassRank.rank_pos_iff_even
  PrimeFactors.SelectedSquareClassRank.pair_factors
  PrimeFactors.SelectedSquareClassRank.hypotheses from PrimeFactors.SelectedSquareClassRank
open private PrimeFactors.SingleSquareSumModSixteen.localBit
  PrimeFactors.SingleSquareSumModSixteen.square_local from PrimeFactors.SingleSquareSumModSixteen
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

/-- Adjoin √n and either √2 or √−2 to ℚ inside ℂ. -/
noncomputable def field (imaginary : Bool) (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {((if imaginary then Complex.I else 1) * (Real.sqrt 2 : ℂ)),
    (Real.sqrt n : ℂ)}

private theorem ofReal_sqrt_integral (n : ℕ) : IsIntegral ℚ (Real.sqrt n : ℂ) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (n:ℚ)))

instance (b : Bool) (n : ℕ) : NumberField (field b n) where
  to_finiteDimensional := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · apply IsIntegral.mul _ (by simpa using ofReal_sqrt_integral 2)
      cases b
      · exact isIntegral_one
      · apply IsIntegral.of_pow (n := 2) (by decide)
        rw [if_pos rfl,Complex.I_sq]
        exact isIntegral_one.neg
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ofReal_sqrt_integral n

/-- Ordinary ideal-class 2-rank in the chosen quartic field. -/
noncomputable def rank (b : Bool) (n : ℕ) := twoRank (ClassGroup (𝓞 (field b n)))

/-- Odd primes over a divisor of n split in the base according to the
square status of the base radicand. The formula inputs use n ≡ 1 mod 8. -/
noncomputable def splits (d : ℤ) (n : ℕ) : Finset ℕ := by
  classical exact n.primeFactors.filter (fun p => IsSquare (d : ZMod p))

/-- At these split primes, −1 has nonsquare residue. -/
noncomputable def bad (d : ℤ) (n : ℕ) : Finset ℕ := by
  classical exact (splits d n).filter (fun p => ¬ IsSquare (-1 : ZMod p))

/-- Hensel lifting at 1 supplies the square over the 2-adic integers
needed by the relative ramification count. -/
theorem dyadic_square {n : ℕ} (one : n%8=1) : IsSquare (n:ℤ_[2]) := by
  let f : Polynomial ℤ_[2] := Polynomial.X^2-Polynomial.C (n:ℤ_[2])
  have dvd : (2^3:ℤ) ∣ (1-(n:ℤ)) := by omega
  have bound := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr dvd
  have normTwo : ‖(2:ℤ_[2])‖=(2:ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  have test : ‖f.eval 1‖ < ‖f.derivative.eval 1‖^2 := by
    have hv : f.eval 1 = 1-(n:ℤ_[2]) := by simp [f]
    have hd : f.derivative.eval 1 = (2:ℤ_[2]) := by norm_num [f,Polynomial.derivative_X_pow]
    rw [hv,hd,normTwo]
    push_cast at bound
    norm_num at bound ⊢
    linarith
  obtain ⟨z,hz,_⟩ := hensels_lemma test
  refine ⟨z,?_⟩
  simpa [f,pow_two] using (sub_eq_zero.mp (by simpa [f] using hz) : z^2=(n:ℤ_[2])).symm

/-- Odd radicand specialization of the ambiguous class number and Hasse
norm formulas over ℚ(√−2), including the local test for its unit −1. -/
def ImaginaryGenusInput : Prop := ∀ n : ℕ, 1<n → Squarefree n → Odd n → IsSquare (n:ℤ_[2]) →
  rank true n = n.primeFactors.card + (splits (-2) n).card - 1 -
    (if (bad (-2) n).Nonempty then 1 else 0)

/-- The m = 2 case of Azizi and Mouhib's rank and unit-index formula,
with the ramified-place count specialized to n ≡ 1 mod 8. -/
def RealGenusInput : Prop := ∀ n : ℕ, 1<n → Squarefree n → Odd n → IsSquare (n:ℤ_[2]) →
  (∃ p ∈ n.primeFactors, p%4=3) →
  rank false n = n.primeFactors.card + (splits 2 n).card - 2 -
    (if (bad 2 n).Nonempty then 1 else 0)

/-- The portion of Azizi and Mouhib's Theorem 2(2) needed here. When
every odd divisor is 1 modulo 4, the logarithmic unit index is at most
one. If no divisor splits in ℚ(√2), its quartic-symbol test is vacuous. -/
def RealPositiveInput : Prop := ∀ n : ℕ, 1<n → Squarefree n → Odd n → IsSquare (n:ℤ_[2]) →
  (∀ p ∈ n.primeFactors, p%4=1) →
  ∃ e : ℕ, e≤1 ∧ ((splits 2 n).card=0 → e=0) ∧
    rank false n = n.primeFactors.card + (splits 2 n).card - 1 - e

private theorem equal_ends {p q : ℕ} (pp : Odd p) (qp : Odd q) (one : (p*q)%8=1) :
    (p%8=1 ∧ q%8=1) ∨ (p%8=3 ∧ q%8=3) ∨ (p%8=5 ∧ q%8=5) ∨ (p%8=7 ∧ q%8=7) := by
  have t : ∀ a b : Fin 8, a.val%2=1 → b.val%2=1 → (a.val*b.val)%8=1 →
    (a.val=1 ∧ b.val=1) ∨ (a.val=3 ∧ b.val=3) ∨
    (a.val=5 ∧ b.val=5) ∨ (a.val=7 ∧ b.val=7) := by decide +kernel
  exact t ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨q%8,Nat.mod_lt _ (by decide)⟩
    (by simpa using Nat.odd_iff.mp pp) (by simpa using Nat.odd_iff.mp qp)
    (by simpa only [← Nat.mul_mod] using one)

private theorem reduction {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (same : p%8=q%8) (d : ℤ) (primeTest : ℕ → Bool)
    (hp : IsSquare (d:ZMod p) ↔ primeTest p=true)
    (hq : IsSquare (d:ZMod q) ↔ primeTest p=true) :
    (splits d (p*q)).card = (if primeTest p then 2 else 0) ∧
    ((bad d (p*q)).Nonempty ↔ primeTest p=true ∧ p%4=3) := by
  classical
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have four : p%4=q%4 := (show p ≡ q [MOD 8] from same).of_dvd (by decide)
  have n₁ : ¬IsSquare (-1:ZMod p) ↔ p%4=3 := by simp [ZMod.exists_sq_eq_neg_one_iff]
  have n₂ : ¬IsSquare (-1:ZMod q) ↔ p%4=3 := by simp [ZMod.exists_sq_eq_neg_one_iff,four]
  simp only [bad,splits,PrimeFactors.SelectedSquareClassRank.pair_factors pp qp]
  by_cases h : primeTest p=true <;> by_cases k : p%4=3 <;>
    simp [Finset.filter_insert,Finset.filter_singleton,hp,hq,n₁,n₂,h,k,ne]

/-- Ranks over the imaginary base, indexed by the common prime ending. -/
theorem imaginary_rank (input : ImaginaryGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    rank true (p*q) = if p%8=1 then 3 else if p%8=3 then 2 else 1 := by
  obtain ⟨big,odd,sf⟩ := PrimeFactors.SelectedSquareClassRank.hypotheses pp qp ne po qo
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have ends := equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one
  have same : p%8=q%8 := by rcases ends with h|h|h|h <;> omega
  have red := reduction pp qp ne same (-2) (fun r => decide (r%8=1 ∨ r%8=3))
    (by simpa using ZMod.exists_sq_eq_neg_two_iff (p := p) po)
    (by simpa [same] using ZMod.exists_sq_eq_neg_two_iff (p := q) qo)
  rw [input _ (by omega) sf odd (dyadic_square one),red.1,
    PrimeFactors.SelectedSquareClassRank.pair_factors pp qp,Finset.card_pair ne]
  simp only [red.2,decide_eq_true_eq]
  rcases ends with h|h|h|h <;> simp [h.1,show p%4=p%8%4 by omega,h.1]

/-- On the negative first branch the real quartic has rank zero for (3,3)
and rank one for (7,7). -/
theorem real_rank (input : RealGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (p3 : p%4=3) (one : (p*q)%8=1) :
    rank false (p*q) = if p%8=7 then 1 else 0 := by
  obtain ⟨big,odd,sf⟩ := PrimeFactors.SelectedSquareClassRank.hypotheses pp qp ne po qo
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have ends := equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one
  have same : p%8=q%8 := by rcases ends with h|h|h|h <;> omega
  have red := reduction pp qp ne same 2 (fun r => decide (r%8=1 ∨ r%8=7))
    (by simpa using ZMod.exists_sq_eq_two_iff (p := p) po)
    (by simpa [same] using ZMod.exists_sq_eq_two_iff (p := q) qo)
  have has : ∃ r ∈ (p*q).primeFactors, r%4=3 :=
    ⟨p,by simp [PrimeFactors.SelectedSquareClassRank.pair_factors pp qp],p3⟩
  rw [input _ (by omega) sf odd (dyadic_square one) has,red.1,
    PrimeFactors.SelectedSquareClassRank.pair_factors pp qp,Finset.card_pair ne]
  simp only [red.2,decide_eq_true_eq]
  rcases ends with h|h|h|h <;> simp [h.1,p3]
  omega

/-- On the positive first branch, the real quartic has rank two or three
for (1,1), and rank one for (5,5). -/
theorem real_positive_rank (input : RealPositiveInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (p1 : p%4=1) (one : (p*q)%8=1) :
    (p%8=1 → rank false (p*q)=2 ∨ rank false (p*q)=3) ∧
    (p%8=5 → rank false (p*q)=1) := by
  obtain ⟨big,odd,sf⟩ := PrimeFactors.SelectedSquareClassRank.hypotheses pp qp ne po qo
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have ends := equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one
  have same : p%8=q%8 := by rcases ends with h|h|h|h <;> omega
  have q1 : q%4=1 := by omega
  have good : ∀ t ∈ (p*q).primeFactors, t%4=1 := by
    simp [PrimeFactors.SelectedSquareClassRank.pair_factors pp qp,p1,q1]
  obtain ⟨e,bound,empty,equation⟩ := input _ (by omega) sf odd (dyadic_square one) good
  have red := reduction pp qp ne same 2 (fun r => decide (r%8=1 ∨ r%8=7))
    (by simpa using ZMod.exists_sq_eq_two_iff (p := p) po)
    (by simpa [same] using ZMod.exists_sq_eq_two_iff (p := q) qo)
  rw [red.1] at empty equation
  rw [PrimeFactors.SelectedSquareClassRank.pair_factors pp qp,Finset.card_pair ne] at equation
  constructor
  · intro h
    simp [h] at equation
    omega
  · intro h
    simp [h] at empty equation
    omega

/-- A single supplied ordinary class-number parity answers the second
square question when the first square question has a negative answer. -/
theorem second_iff_even (input : RealGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (p3 : p%4=3) (one : (p*q)%8=1) :
    IsSquare (2:ZMod (p*q)) ↔ Even (NumberField.classNumber (field false (p*q))) := by
  rw [NumberField.classNumber,←PrimeFactors.SelectedSquareClassRank.rank_pos_iff_even]
  change _ ↔ 0<rank false (p*q)
  rw [real_rank input pp qp ne po qo p3 one,PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  have ends := equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one
  rcases ends with h|h|h|h <;> simp [h.1,h.2]
  omega

/-- The two actual ordinary 2-ranks supply both requested square answers
when the second one is needed. Elsewhere the first rank already suffices. -/
theorem answers_from_ranks (gaussian : GenusRankInput) (other : ImaginaryGenusInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) :
    let n := p*q
    let first := fieldTwoRank n
    DyadicSquareDecisionReadout.Answers n (decide (2≤first))
      (decide (first=rank true n)) := by
  dsimp only
  constructor
  · simpa only [decide_eq_true_eq] using (selected_iff_rank gaussian pp qp ne po qo).symm
  intro one
  have ⟨r₃,r₂,r₁⟩ := ranks_at_one gaussian pp qp ne po qo one
  rw [decide_eq_true_eq,imaginary_rank other pp qp ne po qo one,
    PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  rcases equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one with h|h|h|h <;>
    simp_all

/-- The second reading can instead use real quartic ordinary class-number
parity on the rank-one branch, without knowing either prime residue. -/
theorem answers_from_parity (gaussian : GenusRankInput) (other : RealGenusInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) :
    let n := p*q
    let first := fieldTwoRank n
    DyadicSquareDecisionReadout.Answers n (decide (2≤first))
      (decide (first=3 ∨ (first=1 ∧ Even (NumberField.classNumber (field false n))))) := by
  dsimp only
  constructor
  · simpa only [decide_eq_true_eq] using (selected_iff_rank gaussian pp qp ne po qo).symm
  intro one
  have ⟨r₃,r₂,r₁⟩ := ranks_at_one gaussian pp qp ne po qo one
  rw [decide_eq_true_eq]
  by_cases low : fieldTwoRank (p*q)=1
  · have ends := r₁.mp low
    have p3 : p%4=3 := by rcases ends with h|h <;> omega
    simp [low,second_iff_even other pp qp ne po qo p3 one]
  · rw [PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
    simp only [low,false_and,or_false,r₃]
    rcases equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one with h|h|h|h <;>
      simp_all

/-- An alternative using only totally real fields at n ≡ 1 mod 8. The
quartic rank returns both decisions immediately unless it is one. Only in
that case does the readout use the parity of its quadratic subfield. -/
theorem real_fields_readout (quad : RealGenusRankInput) (neg : RealGenusInput) (pos : RealPositiveInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%8=1) :
    let n := p*q
    let r := rank false n
    let even := Even (NumberField.classNumber (realQuadratic n))
    DyadicSquareDecisionReadout.Answers n (decide (2≤r ∨ (r=1 ∧ even)))
      (decide (2≤r ∨ (r=1 ∧ ¬even))) := by
  dsimp only
  have four : (p*q)%4=1 := by omega
  have first : SquareAnswer (p*q) ↔ p%4≠3 := by
    rw [PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo]
    simp [PrimeFactors.SingleSquareSumModSixteen.localBit,four]
  have parity := (selected_iff_even_real quad pp qp ne po qo four).symm.trans first
  simp only [DyadicSquareDecisionReadout.Answers,decide_eq_true_eq,one,true_implies,parity,first,
    PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  rcases equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one with h|h|h|h
  · have R := (real_positive_rank pos pp qp ne po qo (by omega) one).1 h.1
    omega
  · have R := real_rank neg pp qp ne po qo (by omega) one
    simp [h.1] at R
    omega
  · have R := (real_positive_rank pos pp qp ne po qo (by omega) one).2 h.1
    omega
  · have R := real_rank neg pp qp ne po qo (by omega) one
    simp [h.1] at R
    omega

/-- All four ordinary class numbers considered here are even on both
positive first branches, so their parities leave (1,1) and (5,5) tied. -/
theorem four_even (gaussian : GenusRankInput) (quad : RealGenusRankInput)
    (imag : ImaginaryGenusInput) (pos : RealPositiveInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%8=1) (yes : SquareAnswer (p*q)) :
    let n := p*q
    Even (NumberField.classNumber (realQuadratic n)) ∧
    Even (NumberField.classNumber (biquadratic n)) ∧
    Even (NumberField.classNumber (field true n)) ∧
    Even (NumberField.classNumber (field false n)) := by
  dsimp only
  have four : (p*q)%4=1 := by omega
  have pNot : p%4≠3 := by
    simpa [PrimeFactors.SingleSquareSumModSixteen.localBit,four] using
      (PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo).mp yes
  have ends := equal_ends (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo) one
  have p1 : p%4=1 := by rcases ends with h|h|h|h <;> omega
  refine ⟨(selected_iff_even_real quad pp qp ne po qo four).mp yes,?_,?_,?_⟩
  · apply (PrimeFactors.SelectedSquareClassRank.rank_pos_iff_even _).mp
    exact Nat.zero_lt_two.trans_le ((selected_iff_rank gaussian pp qp ne po qo).mp yes)
  · apply (PrimeFactors.SelectedSquareClassRank.rank_pos_iff_even _).mp
    change 0<rank true (p*q)
    rw [imaginary_rank imag pp qp ne po qo one]
    split_ifs <;> decide
  · apply (PrimeFactors.SelectedSquareClassRank.rank_pos_iff_even _).mp
    change 0<rank false (p*q)
    have range := real_positive_rank pos pp qp ne po qo p1 one
    rcases ends with h|h|h|h <;> omega

end PrimeFactors.BiquadraticSecondSquare
