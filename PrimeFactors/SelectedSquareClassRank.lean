import PrimeFactors.DyadicSquareDecisionReadout
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # A class-group reading of the selected square

The external inputs below are the odd case of Proposition 2.5 and the
1 modulo 4 case of Lemma 2.3 in Fouvry and Koymans,
[On Dirichlet biquadratic fields](https://doi.org/10.5802/jtnb.1220).
Both refer to the ordinary ideal class group. We instantiate those inputs
for distinct odd primes and compare the resulting ranks with the
supplementary quadratic reciprocity laws. Evaluating the prime counts in
the genus formulas requires information about the individual prime divisors.
The reading from a class group requires an independent computation of that group
or of the relevant invariant.

For a classical cost comparison, de Boer, Pellet-Mary and Wesolowski
[Theorem 1.3](https://arxiv.org/html/2512.01588v2#S1) give expected
subexponential class-group computation at fixed degree under ERH, given an
LLL-reduced basis of the maximal order. For odd squarefree n, take d to be
whichever of n and −n is 1 modulo 4. The basis 1, i, w, iw with
w = (1 + √d)/2 and discriminant 16n² follow from
[Williams, Theorems 2(v) and 3(ii)](https://doi.org/10.4153/CMB-1970-094-8)
applied to −1 and −d. All four basis elements are specified by n. Basis
reduction has polynomial cost in this fixed dimension. For comparison,
[Lenstra and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)
give a general unconditional expected subexponential factoring bound of the
same L(1/2) type. These running time results are external to the Lean proofs. -/

namespace PrimeFactors.SelectedSquareClassRank

open SingleSquareSumModSixteen
open private PrimeFactors.SingleSquareSumModSixteen.localBit
  PrimeFactors.SingleSquareSumModSixteen.square_local from PrimeFactors.SingleSquareSumModSixteen
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout
open scoped NumberField

/-- The field generated inside ℂ by i and the positive real square root of n. -/
noncomputable def biquadratic (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I, (Real.sqrt n : ℂ)}

/-- The field generated inside ℝ by the positive square root of n. -/
noncomputable def realQuadratic (n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt n}

private theorem sqrt_integral (n : ℕ) : IsIntegral ℚ (Real.sqrt n) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [Real.sq_sqrt (by positivity)]
  simpa using (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := (n:ℚ)))

instance (n : ℕ) : NumberField (biquadratic n) where
  to_finiteDimensional := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · apply IsIntegral.of_pow (n := 2) (by decide)
      rw [Complex.I_sq]
      exact isIntegral_one.neg
    · obtain rfl := Set.mem_singleton_iff.mp hx
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
      simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (n:ℚ)))

instance (n : ℕ) : NumberField (realQuadratic n) where
  to_finiteDimensional := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact sqrt_integral n

/-- The base-two logarithm of the index of the squares in a finite abelian group.
The quotient by squares is a vector space over the two-element field. -/
noncomputable def twoRank (G : Type*) [CommGroup G] [Finite G] : ℕ :=
  Nat.log 2 (powMonoidHom (α := G) 2).range.index

/-- Ordinary class-group 2-rank of the Dirichlet biquadratic field. -/
noncomputable def fieldTwoRank (n : ℕ) : ℕ := twoRank (ClassGroup (𝓞 (biquadratic n)))

/-- Number of distinct prime divisors congruent to one modulo four. -/
noncomputable def omegaOne (n : ℕ) : ℕ := (n.primeFactors.filter (fun p => p%4=1)).card

/-- Number of distinct prime divisors congruent to three modulo four. -/
noncomputable def omegaThree (n : ℕ) : ℕ := (n.primeFactors.filter (fun p => p%4=3)).card

/-- Whether a prime divisor is five modulo eight. -/
def fivePresent (n : ℕ) : Prop := ∃ p ∈ n.primeFactors, p%8=5

noncomputable instance (n : ℕ) : Decidable (fivePresent n) := inferInstanceAs (Decidable (∃ p ∈ n.primeFactors, p%8=5))

/-- Fouvry–Koymans' expression specialized to odd squarefree n ≥ 3. -/
noncomputable def rankFormula (n : ℕ) : ℕ :=
  2*omegaOne n + omegaThree n - 1 - (if fivePresent n then 1 else 0)

/-- Explicit external input, restricted to odd radicands. -/
def GenusRankInput : Prop :=
  ∀ n : ℕ, 3≤n → Odd n → Squarefree n → fieldTwoRank n=rankFormula n

/-- External ordinary real quadratic genus formula restricted to n ≡ 1 mod 4. -/
def RealGenusRankInput : Prop :=
  ∀ n : ℕ, 3≤n → Squarefree n → n%4=1 →
    twoRank (ClassGroup (𝓞 (realQuadratic n))) =
      n.primeFactors.card - (if omegaThree n=0 then 1 else 2)

private theorem rank_pos_iff_even (G : Type*) [CommGroup G] [Fintype G] :
    0<twoRank G ↔ Even (Fintype.card G) := by
  let f := powMonoidHom (α := G) 2
  have hc : Nat.card f.ker=f.range.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    rw [←Subgroup.index_ker f,f.ker.card_mul_index,Subgroup.index_ker,f.range.index_mul_card]
  change 0<Nat.log 2 f.range.index ↔ _
  rw [←hc,Nat.log_pos_iff,and_iff_left (by decide : 1<2),even_iff_two_dvd]
  change 1<Nat.card f.ker ↔ _
  rw [Finite.one_lt_card_iff_nontrivial,f.ker.nontrivial_iff_exists_ne_one]
  constructor
  · rintro ⟨x,hx,ne⟩
    have eq : orderOf x=2 := orderOf_eq_prime_iff.mpr ⟨hx,ne⟩
    exact eq ▸ orderOf_dvd_card (x := x)
  · intro h
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) 2 h
    obtain ⟨sq,ne⟩ := orderOf_eq_prime_iff.mp hx
    exact ⟨x,sq,ne⟩

private theorem pair_factors {p q : ℕ} (pp : p.Prime) (qp : q.Prime) :
    (p*q).primeFactors={p,q} := by
  rw [Nat.primeFactors_mul pp.ne_zero qp.ne_zero,pp.primeFactors,qp.primeFactors]
  ext x
  simp

private theorem pair_count {p q : ℕ} (ne : p≠q) (P : ℕ→Prop) [DecidablePred P] :
    (({p,q}:Finset ℕ).filter P).card=(if P p then 1 else 0)+(if P q then 1 else 0) := by
  by_cases hp : P p <;> by_cases hq : P q <;> simp [Finset.filter_insert,Finset.filter_singleton,hp,hq,ne]

private def count (m r p q : ℕ) : ℕ :=
  (if p%m=r then 1 else 0)+(if q%m=r then 1 else 0)

private def pairRank (p q : ℕ) : ℕ :=
  2*count 4 1 p q + count 4 3 p q - 1 - (if p%8=5 ∨ q%8=5 then 1 else 0)

private theorem formula_pair {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    rankFormula (p*q)=pairRank p q := by
  have five : fivePresent (p*q) ↔ p%8=5 ∨ q%8=5 := by simp [fivePresent,pair_factors pp qp]
  simp only [rankFormula,omegaOne,omegaThree,pair_factors pp qp,pair_count ne,pairRank,count,five]

private theorem hypotheses {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) :
    3≤p*q ∧ Odd (p*q) ∧ Squarefree (p*q) :=
  ⟨by have := pp.two_le; have := qp.two_le; nlinarith,
    (pp.odd_of_ne_two po).mul (qp.odd_of_ne_two qo),
    (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩⟩

private theorem table (p q : ℕ) (po : Odd p) (qo : Odd q) :
    (PrimeFactors.SingleSquareSumModSixteen.localBit (p*q) p=true ↔ 2≤pairRank p q) ∧
    ((p*q)%4=1 → (PrimeFactors.SingleSquareSumModSixteen.localBit (p*q) p=true ↔ count 4 3 p q=0)) ∧
    ((p*q)%8=1 →
      (pairRank p q=3 ↔ p%8=1 ∧ q%8=1) ∧
      (pairRank p q=2 ↔ p%8=5 ∧ q%8=5) ∧
      (pairRank p q=1 ↔ (p%8=3 ∧ q%8=3) ∨ (p%8=7 ∧ q%8=7))) := by
  let x : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩
  let y : Fin 8 := ⟨q%8,Nat.mod_lt _ (by decide)⟩
  have px : x.val ≡ p [MOD 8] := Nat.mod_modEq ..
  have qy : y.val ≡ q [MOD 8] := Nat.mod_modEq ..
  have tab : ∀ a b : Fin 8, a.val%2=1 → b.val%2=1 →
    (PrimeFactors.SingleSquareSumModSixteen.localBit (a.val*b.val) a.val=true ↔ 2≤pairRank a.val b.val) ∧
    ((a.val*b.val)%4=1 → (PrimeFactors.SingleSquareSumModSixteen.localBit (a.val*b.val) a.val=true ↔ count 4 3 a.val b.val=0)) ∧
    ((a.val*b.val)%8=1 →
      (pairRank a.val b.val=3 ↔ a.val%8=1 ∧ b.val%8=1) ∧
      (pairRank a.val b.val=2 ↔ a.val%8=5 ∧ b.val%8=5) ∧
      (pairRank a.val b.val=1 ↔ (a.val%8=3 ∧ b.val%8=3) ∨ (a.val%8=7 ∧ b.val%8=7))) := by decide +kernel
  specialize tab x y ((show x.val%2=p%2 from px.of_dvd (by decide)).trans (Nat.odd_iff.mp po))
    ((show y.val%2=q%2 from qy.of_dvd (by decide)).trans (Nat.odd_iff.mp qo))
  simpa only [PrimeFactors.SingleSquareSumModSixteen.localBit,pairRank,count,show (x.val*y.val)%8=(p*q)%8 from px.mul qy,
    show (x.val*y.val)%4=(p*q)%4 from (px.mul qy).of_dvd (by decide),
    show x.val%8=p%8 from px,show y.val%8=q%8 from qy,
    show x.val%4=p%4 from px.of_dvd (by decide),show y.val%4=q%4 from qy.of_dvd (by decide)] using tab

/-- For each distinct odd prime pair, the selected numerator is a square
modulo the product precisely when the biquadratic 2-rank is at least two. -/
theorem selected_iff_rank (genus : GenusRankInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) :
    SquareAnswer (p*q) ↔ 2≤fieldTwoRank (p*q) := by
  obtain ⟨big,odd,free⟩ := hypotheses pp qp ne po qo
  rw [genus _ big odd free,formula_pair pp qp ne,PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo]
  exact (table p q (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo)).1

/-- In the one modulo eight branch the rank distinguishes both positive cases.
The two negative cases share rank one. -/
theorem ranks_at_one (genus : GenusRankInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (h : (p*q)%8=1) :
    (fieldTwoRank (p*q)=3 ↔ p%8=1 ∧ q%8=1) ∧
    (fieldTwoRank (p*q)=2 ↔ p%8=5 ∧ q%8=5) ∧
    (fieldTwoRank (p*q)=1 ↔ (p%8=3 ∧ q%8=3) ∨ (p%8=7 ∧ q%8=7)) := by
  obtain ⟨big,odd,free⟩ := hypotheses pp qp ne po qo
  rw [genus _ big odd free,formula_pair pp qp ne]
  exact (table p q (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo)).2.2 h

/-- The ordinary real quadratic class number supplies the selected answer in
the one modulo four branch. -/
theorem selected_iff_even_real (genus : RealGenusRankInput) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (h : (p*q)%4=1) :
    SquareAnswer (p*q) ↔ Even (NumberField.classNumber (realQuadratic (p*q))) := by
  obtain ⟨big,_,free⟩ := hypotheses pp qp ne po qo
  rw [NumberField.classNumber,←rank_pos_iff_even,genus _ big free h,PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo]
  rw [(table p q (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo)).2.1 h]
  have c : omegaThree (p*q) = count 4 3 p q := by
    simp only [omegaThree,pair_factors pp qp,pair_count ne,count]
  rw [←c,pair_factors pp qp,Finset.card_pair ne]
  by_cases zero : omegaThree (p*q)=0 <;> simp [zero]

/-- A positive first answer at one modulo eight makes the same rank sufficient
for both square decisions in the higher-precision sum readout. -/
theorem both_at_one_of_positive (genus : GenusRankInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (h : (p*q)%8=1) (pos : 2≤fieldTwoRank (p*q)) :
    DyadicSquareDecisionReadout.Answers (p*q) true (decide (fieldTwoRank (p*q)=3)) := by
  have first := (selected_iff_rank genus pp qp ne po qo).mpr pos
  have four : (p*q)%4=1 := by omega
  have good (n : ℕ) (b : PrimeFactors.SingleSquareSumModSixteen.localBit (p*q) n=true) : n%4≠3 := by
    simpa [PrimeFactors.SingleSquareSumModSixteen.localBit,four] using b
  have p4 := good p ((PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo).mp first)
  have swapped : SquareAnswer (q*p) := by simpa [Nat.mul_comm] using first
  have qb := (PrimeFactors.SingleSquareSumModSixteen.square_local qp pp ne.symm qo po).mp swapped
  rw [Nat.mul_comm q p] at qb
  have q4 := good q qb
  refine ⟨by simp [first], fun _ => ?_⟩
  rw [decide_eq_true_eq,(ranks_at_one genus pp qp ne po qo h).1,
    PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  omega

/-- Exact prime-factor expressions for a positive of each rank and the two
different negative classes. Each entry has product one modulo eight. -/
theorem formula_controls :
    rankFormula (17*41)=3 ∧ rankFormula (5*13)=2 ∧
    rankFormula (3*11)=1 ∧ rankFormula (7*23)=1 := by
  repeat' apply And.intro
  all_goals rw [formula_pair (by decide) (by decide) (by decide)]
  all_goals decide +kernel

/-- Two actual products with the same public residue modulo sixteen and
rank one give opposite answers for the second square decision. -/
theorem negative_controls (genus : GenusRankInput) :
    33%16=161%16 ∧ fieldTwoRank 33=1 ∧ fieldTwoRank 161=1 ∧
    ¬IsSquare (2:ZMod 33) ∧ IsSquare (2:ZMod 161) := by
  have r₁ := (ranks_at_one (p := 3) (q := 11) genus (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).2.2
  have r₂ := (ranks_at_one (p := 7) (q := 23) genus (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).2.2
  have s₁ := PrimeFactors.DyadicSquareDecisionReadout.two_product (p := 3) (q := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s₂ := PrimeFactors.DyadicSquareDecisionReadout.two_product (p := 7) (q := 23)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide,r₁.mpr (by decide),r₂.mpr (by decide),fun bad => (show ¬((3%8=1 ∨ 3%8=7) ∧ (11%8=1 ∨ 11%8=7)) by decide) (s₁.mp bad),
    s₂.mpr (by decide)⟩

end PrimeFactors.SelectedSquareClassRank
