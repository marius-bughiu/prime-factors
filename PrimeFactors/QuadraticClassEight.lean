import PrimeFactors.SelectedSquareClassRank
import PrimeFactors.DyadicGenus

/-! # Two quadratic class numbers modulo eight

For a product of two distinct odd primes congruent to one modulo eight,
the fields ℚ(√−N) and ℚ(√−2N) have fundamental discriminants −4N and −8N.
Gauss's principal genus theorem and the ramified-prime entries of the Rédei
matrix give the explicit external input below. See Stevenhagen,
[Theorems 2.1, 3.1 and equation (16)](https://arxiv.org/pdf/1806.06250#page=4).
The two prime-discriminant characters used here are those for the dyadic
discriminant and for p*. The third is their product. We do not need the
value of the p* character on the ideal over p. The input describes ideal
classes and character values, without assuming an answer about divisibility
by eight. Lean derives that answer, and the adaptive sum reading, from
elementary finite group theory and the supplementary reciprocity laws. -/

namespace PrimeFactors.QuadraticClassEight

open SelectedSquareClassRank SingleSquareSumModSixteen
open scoped NumberField
open private PrimeFactors.SingleSquareSumModSixteen.localBit
  PrimeFactors.SingleSquareSumModSixteen.square_local from PrimeFactors.SingleSquareSumModSixteen
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

/-- The ordinary imaginary quadratic field inside ℂ. -/
noncomputable def imaginaryQuadratic (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt n : ℂ)}

instance (n : ℕ) : NumberField (imaginaryQuadratic n) where
  to_finiteDimensional := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := -(n:ℚ)))

/-- The second choice doubles the positive radicand. -/
noncomputable def classNumber (twice : Bool) (n : ℕ) : ℕ :=
  NumberField.classNumber (imaginaryQuadratic (if twice then 2*n else n))

/-- Two independent ramified involutions span all involutions. The dyadic
and p* characters detect squares on these classes. The specified signs are
the entries at the off-diagonal positions and the public dyadic entry. -/
structure RamifiedBasis (G : Type*) [CommGroup G] (alpha beta : Prop) where
  T : G
  P : G
  dyadic : G →* ℤ
  oddChar : G →* ℤ
  four : Nat.card (powMonoidHom (α := G) 2).ker = 4
  ramifiedT : T^2=1
  ramifiedP : P^2=1
  nonT : T≠1
  nonP : P≠1
  distinct : T≠P
  spans : ∀ x : G, x^2=1 → x≠1 → x=T ∨ x=P ∨ x=T*P
  principal : ∀ x : G, x^2=1 → (IsSquare x ↔ dyadic x=1 ∧ oddChar x=1)
  dyadicT : dyadic T=1
  dyadicP : dyadic P=1 ↔ alpha
  oddT : oddChar T=1 ↔ beta

/-- The specialization of quadratic genus theory for the fundamental
discriminants −4pq and −8pq. At the prime over p the dyadic signs are
(−1/p) and (−2/p), respectively. At the prime over 2 the odd character
has sign (2/p) in both fields. Both characters are multiplicative. -/
def PrincipalGenusInput : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p≠q → p≠2 → q≠2 → (p*q)%8=1 → ∀ twice : Bool,
    Nonempty (RamifiedBasis (ClassGroup (𝓞 (imaginaryQuadratic (if twice then 2*(p*q) else p*q))))
      (IsSquare (if twice then (-2:ZMod p) else -1)) (IsSquare (2:ZMod p)))

/-- A nonsquare positive integer below the radicand cannot be a norm in
the basis 1, √−n. In the two genus inputs, 2, p and 2p are all below n. -/
theorem no_small_nonsquare_norm {m n : ℕ} (small : m<n) (non : ¬IsSquare m) (x y : ℤ) :
    x^2+(n:ℤ)*y^2 ≠ (m:ℤ) := by
  intro eq
  by_cases zero : y=0
  · simp only [zero,zero_pow (by decide : 2≠0),mul_zero,add_zero] at eq
    apply non
    refine ⟨x.natAbs,?_⟩
    have h := congrArg Int.natAbs eq
    simpa only [pow_two,Int.natAbs_mul,Int.natAbs_natCast] using h.symm
  · have hy : 1≤y^2 := by have := sq_pos_of_ne_zero zero; omega
    have hn : (0:ℤ)≤n := by positivity
    have low := mul_le_mul_of_nonneg_left hy hn
    have hsmall : (m:ℤ)<n := by exact_mod_cast small
    nlinarith [sq_nonneg x]

private theorem eight_iff_involution {G : Type*} [CommGroup G] [Fintype G]
    (four : Nat.card (powMonoidHom (α := G) 2).ker = 4) :
    8 ∣ Nat.card G ↔ ∃ x : G, x^2=1 ∧ x≠1 ∧ IsSquare x := by
  classical
  let f := powMonoidHom (α := G) 2
  have size := f.ker.card_mul_index
  rw [Subgroup.index_ker] at size
  change Nat.card (powMonoidHom (α := G) 2).ker * Nat.card f.range = _ at size
  rw [four] at size
  constructor
  · intro dvd
    have even : 2 ∣ Fintype.card f.range := by
      rw [← Nat.card_eq_fintype_card]
      omega
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card (G := f.range) 2 even
    obtain ⟨sq,ne⟩ := orderOf_eq_prime_iff.mp hz
    obtain ⟨w,hw⟩ := z.property
    refine ⟨z.val, congrArg Subtype.val sq, fun h => ne (Subtype.ext h), w, ?_⟩
    simpa only [f, powMonoidHom_apply, pow_two] using hw.symm
  · rintro ⟨x,inv,non,w,hw⟩
    have res := DyadicGenus.double_genus_of_square_involution
      (show w^2=x by simpa only [pow_two] using hw.symm) non inv
    simpa only [four] using res

/-- The unknown value of the odd character on P drops out. Eight divides
the group order exactly when at least one of the two off-diagonal signs is
positive. -/
theorem eight_iff_sign {G : Type*} [CommGroup G] [Fintype G] {alpha beta : Prop}
    (data : RamifiedBasis G alpha beta) : 8 ∣ Nat.card G ↔ alpha ∨ beta := by
  rw [eight_iff_involution data.four]
  have inv : (data.T*data.P)^2=1 := by rw [mul_pow,data.ramifiedT,data.ramifiedP,one_mul]
  have non : data.T*data.P ≠ 1 := by
    intro h
    apply data.distinct
    calc
      data.T = data.T*(data.P*data.P) := by rw [←sq, data.ramifiedP, mul_one]
      _ = data.P := by rw [←mul_assoc,h,one_mul]
  constructor
  · rintro ⟨x,hx,ne,sq⟩
    obtain ⟨d,o⟩ := (data.principal x hx).mp sq
    rcases data.spans x hx ne with rfl | rfl | rfl
    · exact Or.inr (data.oddT.mp o)
    · exact Or.inl (data.dyadicP.mp d)
    · exact Or.inl (data.dyadicP.mp (by simpa only [map_mul,data.dyadicT,one_mul] using d))
  · rintro (pos | pos)
    · have d := data.dyadicP.mpr pos
      rcases DyadicGenus.positive_among_three data.oddChar data.T data.P with t|p|tp
      · exact ⟨data.T,data.ramifiedT,data.nonT,(data.principal _ data.ramifiedT).mpr ⟨data.dyadicT,t⟩⟩
      · exact ⟨data.P,data.ramifiedP,data.nonP,(data.principal _ data.ramifiedP).mpr ⟨d,p⟩⟩
      · exact ⟨_,inv,non,(data.principal _ inv).mpr ⟨by rw [map_mul,data.dyadicT,d,one_mul],tp⟩⟩
    · exact ⟨data.T,data.ramifiedT,data.nonT,
        (data.principal _ data.ramifiedT).mpr ⟨data.dyadicT,data.oddT.mpr pos⟩⟩

/-- At discriminant −4N the unique failing ending is 3. At −8N it is 5. -/
theorem eight_iff (genus : PrincipalGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) (twice : Bool) :
    8 ∣ classNumber twice (p*q) ↔ p%8 ≠ (if twice then 5 else 3) := by
  obtain ⟨data⟩ := genus p q pp qp ne po qo one twice
  have eight := eight_iff_sign data
  rw [classNumber,NumberField.classNumber,← Nat.card_eq_fintype_card,eight]
  letI : Fact p.Prime := ⟨pp⟩
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  cases twice
  · simp only [Bool.false_eq_true, if_false, ZMod.exists_sq_eq_neg_one_iff, ZMod.exists_sq_eq_two_iff po]
    omega
  · simp only [if_true, ZMod.exists_sq_eq_neg_two_iff po, ZMod.exists_sq_eq_two_iff po]
    omega

/-- The complete residue modulo eight is zero or four. The latter records
an exact 2-adic valuation of two. -/
theorem residue_mod_eight (genus : PrincipalGenusInput) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%8=1) (twice : Bool) :
    classNumber twice (p*q)%8 = if p%8=(if twice then 5 else 3) then 4 else 0 := by
  obtain ⟨data⟩ := genus p q pp qp ne po qo one twice
  have four := (powMonoidHom (α := ClassGroup
    (𝓞 (imaginaryQuadratic (if twice then 2*(p*q) else p*q)))) 2).ker.card_mul_index
  rw [data.four] at four
  change 4*_ = Nat.card _ at four
  rw [Nat.card_eq_fintype_card] at four
  change 4*_ = classNumber twice (p*q) at four
  have div : 4 ∣ classNumber twice (p*q) := ⟨_,four.symm⟩
  have eight := eight_iff genus pp qp ne po qo one twice
  by_cases ends : p%8=(if twice then 5 else 3)
  · rw [if_pos ends]
    have fail : ¬ 8 ∣ classNumber twice (p*q) := fun dvd => eight.mp dvd ends
    omega
  · rw [if_neg ends]
    exact Nat.mod_eq_zero_of_dvd (eight.mpr ends)

/-- The pair of fixed imaginary quadratic class numbers decides the +2
square question by divisibility of both by eight. -/
theorem both_iff_square (genus : PrincipalGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    8 ∣ classNumber false (p*q) ∧ 8 ∣ classNumber true (p*q) ↔ IsSquare (2:ZMod (p*q)) := by
  rw [eight_iff genus pp qp ne po qo one,eight_iff genus pp qp ne po qo one,
    PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  have same := DyadicGenus.same_residue one
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

/-- Choosing the imaginary field by the parity of the ordinary real
quadratic class number gives both answers required by the factor-sum
readout, using one real and one imaginary quadratic field. -/
theorem adaptive_answers (genus : PrincipalGenusInput) (realGenus : RealGenusRankInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%8=1) :
    let first := decide (Even (NumberField.classNumber (realQuadratic (p*q))))
    DyadicSquareDecisionReadout.Answers (p*q) first (decide (8 ∣ classNumber first (p*q))) := by
  dsimp only
  have four : (p*q)%4=1 := by omega
  have read := selected_iff_even_real realGenus pp qp ne po qo four
  have localAnswer := PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo
  simp only [PrimeFactors.SingleSquareSumModSixteen.localBit,four,if_true,decide_eq_true_eq] at localAnswer
  refine ⟨(decide_eq_true_iff ..).trans read.symm,fun _ => ?_⟩
  rw [decide_eq_true_eq,eight_iff genus pp qp ne po qo one,
    PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  have same := DyadicGenus.same_residue one
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  simp only [decide_eq_true_eq,←read,localAnswer]
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
/-- A fixed choice of a single imaginary field can yield the same
entire class number on opposite second answers. Count the primitive
reduced forms up to the classical bound 3a² ≤ |D|. Even the ordered pair
of full imaginary class numbers can coincide for endings 1 and 7. -/
theorem reduced_controls :
    let h := fun d n => DyadicGenus.reducedCountThrough (d*n) ((d*n/3).sqrt)
    (h 4 33,h 8 33)=(4,8) ∧ (h 4 161,h 8 161)=(16,8) ∧
    (h 4 505,h 8 505)=(8,28) ∧ (h 4 697,h 8 697)=(8,48) ∧
    (h 4 553,h 8 553)=(8,48) ∧
    ExactFactorization 33 [3,11] ∧ ExactFactorization 161 [7,23] ∧
    ExactFactorization 505 [5,101] ∧ ExactFactorization 697 [17,41] ∧
    ExactFactorization 553 [7,79] := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  norm_num [ExactFactorization]

end PrimeFactors.QuadraticClassEight
