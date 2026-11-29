import PrimeFactors.QuadraticClassEight

/-! # The ordinary class number of ℚ(√(2pq)) modulo four

The prime discriminants of 8pq are 8,p*,q* when pq ≡ 1 modulo 8. We
specialize Gauss's 2-rank and Rédei's 4-rank for the narrow class group,
the ordinary/narrow index, and the square-class property of Frobenius at
infinity under the local norm condition. These inputs are stated explicitly
in `NarrowGenusInput`. See Stevenhagen, [equations (4), (16), (19) and
Theorem 3.1](https://arxiv.org/pdf/1806.06250#page=3). -/

namespace PrimeFactors.RealQuadraticClassFour

open SelectedSquareClassRank
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

/-- Negative-norm unit in the maximal order ℤ[√(2N)] for odd squarefree N. -/
def negativePell (n : ℕ) : Prop := ∃ x y : ℤ, x^2 - 2*(n:ℤ)*y^2 = -1

noncomputable def ordinary (n : ℕ) : ℕ := NumberField.classNumber (realQuadratic (2*n))

/-- The exact sequence (4) identifies this integer with the narrow class
number. The index is two when the negative Pell equation is insoluble. -/
noncomputable def narrow (n : ℕ) : ℕ := by
  classical exact (if negativePell n then 1 else 2)*ordinary n

/-- The first two rows of the three-column Rédei matrix suffice since
the row sum is zero. The columns are indexed by 2,p,q. -/
private noncomputable def imageRank (s u v : Bool) : ℕ :=
  let bits := [false,true]
  let image := bits.flatMap fun t => bits.flatMap fun i => bits.map fun j =>
    ((s && (i ^^ j)), (s && t) ^^ ((s ^^ v) && i) ^^ (u && j))
  let size := image.eraseDups.length
  if size=4 then 2 else if size=2 then 1 else 0

private theorem rank_table (s u v : Bool) :
    imageRank s u v = if s then 2 else if u || v then 1 else 0 := by
  cases s <;> cases u <;> cases v <;> decide +kernel

/-- The off-diagonal signs (p*/q) encode negative signs as true. For the
common residue classes used here, the sign of −1 switches (p/q) precisely
when both primes are three modulo four. -/
private noncomputable def negativeEntry (p q : ℕ) : Bool := by
  classical exact decide (p%4=3) ^^ decide (¬IsSquare (p:ZMod q))

/-- Dimension of the kernel on the narrow two-torsion predicted by
the three ramified characters. -/
noncomputable def fourRankFormula (p q : ℕ) : ℕ :=
  2 - imageRank (decide (p%8=3 ∨ p%8=5)) (negativeEntry p q) (negativeEntry q p)

/-- The narrow 2-Sylow group has cyclic factors of orders 2^a, 2^b.
The 4-rank counts exponents at least two. In the all-positive
prime-discriminant case the infinity class is a square involution.
When a=b=1 it must vanish, so the negative Pell equation is soluble. -/
structure NarrowData (p q : ℕ) where
  a : ℕ
  b : ℕ
  oddPart : ℕ
  pos : 1≤a
  ordered : a≤b
  odd : Odd oddPart
  order : narrow (p*q) = 2^(a+b)*oddPart
  fourRank : (if 2≤a then 1 else 0)+(if 2≤b then 1 else 0) = fourRankFormula p q
  infinity : p%4=1 → q%4=1 → a=1 → b=1 → negativePell (p*q)

/-- External bridge for the actual narrow order, restricted to 8pq.
No conclusion about the ordinary order modulo four is assumed. -/
def NarrowGenusInput : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p≠q → p≠2 → q≠2 →
  (p*q)%8=1 → Nonempty (NarrowData p q)

open scoped Classical in
/-- The off-diagonal entries give ranks zero, one, or two. Only the
one-ending case depends on the mutual quadratic character. -/
theorem narrow_four_rank {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (qo : q≠2) (one : (p*q)%8=1) :
    fourRankFormula p q = if p%8=3 ∨ p%8=5 then 0 else if p%8=7 then 1
      else if IsSquare (p:ZMod q) then 2 else 1 := by
  classical
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have same := DyadicGenus.same_residue one
  have even : p%2=1 := by have := Nat.odd_iff.mp (qp.odd_of_ne_two qo); omega
  by_cases special : p%8=3 ∨ p%8=5
  · simp [fourRankFormula,rank_table,special]
  by_cases seven : p%8=7
  · have p4 : p%4=3 := by omega
    have q4 : q%4=3 := by omega
    have reciprocity := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three p4 q4 ne
    by_cases h : IsSquare (p:ZMod q) <;>
      simp [fourRankFormula,rank_table,negativeEntry,special,seven,p4,q4,reciprocity,h]
  · have p4 : p%4=1 := by omega
    have q4 : q%4=1 := by omega
    have reciprocity := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one p4 qo
    by_cases h : IsSquare (p:ZMod q) <;>
      simp [fourRankFormula,rank_table,negativeEntry,special,seven,p4,q4,reciprocity,h]

/-- A prime factor three modulo four excludes a unit of norm −1. -/
theorem no_negative_unit {p q : ℕ} (pp : p.Prime) (p3 : p%4=3) : ¬negativePell (p*q) := by
  rintro ⟨x,y,h⟩
  letI : Fact p.Prime := ⟨pp⟩
  have red := congrArg (Int.castRingHom (ZMod p)) h
  have eq : (x:ZMod p)^2 = -1 := by simpa using red
  have square : IsSquare (-1:ZMod p) := ⟨x, by simpa only [pow_two] using eq.symm⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp square) p3

private theorem exponents_one {p q : ℕ} (d : NarrowData p q) (rank : fourRankFormula p q=0) :
    d.a=1 ∧ d.b=1 := by
  have t := d.fourRank
  rw [rank] at t
  have := d.pos
  have := d.ordered
  split_ifs at t <;> omega

private theorem powers_dvd {p q k : ℕ} (d : NarrowData p q) (h : k≤d.a+d.b) :
    2^k ∣ narrow (p*q) := by
  rw [d.order]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _

/-- On the three-ending branch the ordinary class number is twice an odd
number. On the five-ending branch negative Pell is always soluble and
the ordinary class number is four times an odd number. -/
theorem exact_branches (genus : NarrowGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    (p%8=3 → ¬negativePell (p*q) ∧ ∃ k : ℕ, Odd k ∧ ordinary (p*q)=2*k) ∧
    (p%8=5 → negativePell (p*q) ∧ ∃ k : ℕ, Odd k ∧ ordinary (p*q)=4*k) := by
  classical
  obtain ⟨d⟩ := genus p q pp qp ne po qo one
  have spec := narrow_four_rank pp qp ne qo one
  have same := DyadicGenus.same_residue one
  constructor
  · intro three
    obtain ⟨a,b⟩ := exponents_one d (by simp [three] at spec; exact spec)
    have unit := no_negative_unit (q := q) pp (by omega : p%4=3)
    have ord := d.order
    simp [narrow,unit,a,b] at ord
    exact ⟨unit,d.oddPart,d.odd,by omega⟩
  · intro five
    obtain ⟨a,b⟩ := exponents_one d (by simp [five] at spec; exact spec)
    have unit := d.infinity (by omega) (by omega) a b
    have ord := d.order
    simp [narrow,unit,a,b] at ord
    exact ⟨unit,d.oddPart,d.odd,ord⟩

/-- Bounds in the two variable branches. A mutual square improves the
one-ending branch by one power of two. The narrow-to-ordinary index is
retained exactly by `narrow`. -/
theorem variable_branches (genus : NarrowGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    (p%8=1 → 8∣narrow (p*q) ∧ (IsSquare (p:ZMod q) → 16∣narrow (p*q))) ∧
    (p%8=7 → ¬negativePell (p*q) ∧ 8∣narrow (p*q)) := by
  classical
  obtain ⟨d⟩ := genus p q pp qp ne po qo one
  have spec := narrow_four_rank pp qp ne qo one
  have ranks := d.fourRank
  rw [spec] at ranks
  have := d.pos
  have := d.ordered
  constructor
  · intro oneP
    simp [oneP] at ranks
    constructor
    · apply powers_dvd (k:=3) d
      split_ifs at ranks <;> omega
    · intro pos
      apply powers_dvd (k:=4) d
      simp [pos] at ranks
      split_ifs at ranks <;> omega
  · intro seven
    refine ⟨no_negative_unit pp (by omega),powers_dvd (k:=3) d ?_⟩
    simp [seven] at ranks
    split_ifs at ranks <;> omega

/-- Ordinary divisibility by four isolates precisely the three-ending
case, including both possible unit signs on the one-ending branch. -/
theorem four_iff (genus : NarrowGenusInput) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    4∣ordinary (p*q) ↔ p%8≠3 := by
  classical
  have fixed := exact_branches genus pp qp ne po qo one
  have bounds := variable_branches genus pp qp ne po qo one
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  by_cases three : p%8=3
  · obtain ⟨k,kh,eq⟩ := (fixed.1 three).2
    obtain ⟨r,hr⟩ := kh
    omega
  by_cases five : p%8=5
  · obtain ⟨k,_,eq⟩ := (fixed.2 five).2
    exact iff_of_true ⟨k,eq⟩ three
  have higher : 8∣narrow (p*q) := by
    rcases (show p%8=1 ∨ p%8=7 by omega) with h|h
    · exact (bounds.1 h).1
    · exact (bounds.2 h).2
  unfold narrow at higher
  split_ifs at higher <;> try simp only [one_mul] at higher
  all_goals omega

/-- The narrow order alone decides whether 2 is a square in the product,
including both possible signs of a fundamental unit. -/
theorem narrow_iff_square (genus : NarrowGenusInput) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    8∣narrow (p*q) ↔ IsSquare (2:ZMod (p*q)) := by
  classical
  rw [PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo]
  have same := DyadicGenus.same_residue one
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  by_cases special : p%8=3 ∨ p%8=5
  · obtain ⟨d⟩ := genus p q pp qp ne po qo one
    have spec := narrow_four_rank pp qp ne qo one
    obtain ⟨a,b⟩ := exponents_one d (by simpa [special] using spec)
    have ord := d.order
    rw [a,b] at ord
    obtain ⟨k,oddPart⟩ := d.odd
    norm_num at ord
    omega
  · have bounds := variable_branches genus pp qp ne po qo one
    rcases (show p%8=1 ∨ p%8=7 by omega) with h|h
    · exact iff_of_true (bounds.1 h).1 (by omega)
    · exact iff_of_true (bounds.2 h).2 (by omega)

/-- The narrow real class number and the sum of the two imaginary class
numbers have the same residue modulo eight. All three discriminants are
specified by the product. -/
theorem three_discriminants (genus : NarrowGenusInput) (imaginary : QuadraticClassEight.PrincipalGenusInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%8=1) :
    narrow (p*q) ≡ QuadraticClassEight.classNumber false (p*q)+
      QuadraticClassEight.classNumber true (p*q) [MOD 8] := by
  classical
  obtain ⟨d⟩ := genus p q pp qp ne po qo one
  have spec := narrow_four_rank pp qp ne qo one
  have bounds := variable_branches genus pp qp ne po qo one
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  unfold Nat.ModEq
  rw [Nat.add_mod,QuadraticClassEight.residue_mod_eight imaginary pp qp ne po qo one,
    QuadraticClassEight.residue_mod_eight imaginary pp qp ne po qo one]
  simp only [Bool.false_eq_true,if_false,if_true]
  by_cases special : p%8=3 ∨ p%8=5
  · obtain ⟨a,b⟩ := exponents_one d (by simpa [special] using spec)
    have ord := d.order
    rw [a,b] at ord
    obtain ⟨k,oddPart⟩ := d.odd
    norm_num at ord
    rcases special with h | h <;> simp [h] <;> omega
  · rcases (show p%8=1 ∨ p%8=7 by omega) with h|h
    · have dvd := (bounds.1 h).1
      simp [h,Nat.mod_eq_zero_of_dvd dvd]
    · have dvd := (bounds.2 h).2
      simp [h,Nat.mod_eq_zero_of_dvd dvd]

/-- In the real field alone, solubility of negative Pell and the ordinary
residue four modulo eight single out the five-ending case. -/
theorem five_iff (genus : NarrowGenusInput) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    p%8=5 ↔ negativePell (p*q) ∧ ordinary (p*q)%8=4 := by
  classical
  have fixed := exact_branches genus pp qp ne po qo one
  constructor
  · intro five
    obtain ⟨neg,k,⟨t,odd⟩,eq⟩ := fixed.2 five
    exact ⟨neg,by omega⟩
  · rintro ⟨neg,res⟩
    have fail : ¬(8∣narrow (p*q)) := by simp only [narrow,neg,if_true,one_mul]; omega
    rw [narrow_iff_square genus pp qp ne po qo one,
      PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp ne po qo] at fail
    have same := DyadicGenus.same_residue one
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
    have three : p%8≠3 := fun x => (fixed.1 x).1 neg
    omega

/-- Two real fields supply the selected square answers, using the ordinary
order in the first one and the narrow order in the second one. -/
theorem real_answers (genus : NarrowGenusInput) (realGenus : RealGenusRankInput) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) :
    DyadicSquareDecisionReadout.Answers (p*q)
      (decide (Even (NumberField.classNumber (realQuadratic (p*q))))) (decide (8 ∣ narrow (p*q))) :=
  ⟨(decide_eq_true_iff ..).trans (selected_iff_even_real realGenus pp qp ne po qo (by omega)).symm,
    fun _ => (decide_eq_true_iff ..).trans (narrow_iff_square genus pp qp ne po qo one)⟩

/-- Within the one modulo eight branch, this real quadratic scalar gives
the same divisibility bit as the imaginary discriminant −4N. -/
theorem agrees_imaginary (genus : NarrowGenusInput) (imaginary : QuadraticClassEight.PrincipalGenusInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%8=1) :
    4∣ordinary (p*q) ↔ 8∣QuadraticClassEight.classNumber false (p*q) :=
  (four_iff genus pp qp ne po qo one).trans (QuadraticClassEight.eight_iff imaginary pp qp ne po qo one false).symm

end PrimeFactors.RealQuadraticClassFour
