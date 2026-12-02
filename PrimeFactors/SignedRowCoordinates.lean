import PrimeFactors.OddGridSignedRelationThird

/-! Candidate rows of a fixed nonzero product have a coordinate on a field
of odd characteristic. Signed-relation neighbors occupy consecutive positions. -/
namespace PrimeFactors.SignedRowCoordinates

open OddGridSignedRelation OddPrefixShiftKernel
open private roots from PrimeFactors.OddGridSignedRelation

variable {F : Type*} [Field F] {n a b c e : F}

/-- The squared midpoint divided by the product. -/
def coordinate (n a b : F) := ((a+b)/2)^2/n

/-- Two consecutive positions must have the square class of n, or be zero. -/
def Vertex (n t : F) := IsSquare (n*t) ∧ IsSquare (n*(t-1))

private theorem midpoint (np : n≠0) : n*coordinate n a b=((a+b)/2)^2 := by
  rw [coordinate,mul_comm,div_mul_cancel₀ _ np]

private theorem gap (two : (2:F)≠0) (np : n≠0) (p : a*b=n) :
    n*(coordinate n a b-1)=((a-b)/2)^2 := by
  rw [mul_sub,midpoint np,←p,mul_one]; field_simp; ring

/-- Every admissible position comes from a pair with product n. -/
theorem realized (two : (2:F)≠0) (np : n≠0) (t : F) :
    (∃ a b, a*b=n ∧ coordinate n a b=t) ↔ Vertex n t := by
  constructor
  · rintro ⟨a,b,p,rfl⟩
    exact ⟨(isSquare_iff_exists_sq _).mpr ⟨_,midpoint np⟩,(isSquare_iff_exists_sq _).mpr ⟨_,gap two np p⟩⟩
  · rintro ⟨hs,hg⟩
    obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
    obtain ⟨g,hg⟩ := (isSquare_iff_exists_sq _).mp hg
    refine ⟨s+g,s-g,by linear_combination hg-hs,?_⟩
    unfold coordinate; apply (div_eq_iff np).mpr
    rw [show (s+g+(s-g))/2=s by field_simp; ring]; linear_combination -hs

/-- The coordinate identifies exactly one class up to swapping and common sign. -/
theorem same_iff (two : (2:F)≠0) (np : n≠0) (ab : a*b=n) (ce : c*e=n) :
    coordinate n a b=coordinate n c e ↔ Equivalent a b c e := by
  constructor
  · intro eq
    have scaled := congrArg (n*·) eq
    dsimp only at scaled
    rw [midpoint np,midpoint np] at scaled
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp scaled with pos|neg
    · have h := roots (a:=a) (b:=b) (c:=c) (e:=e) ((div_left_inj' two).mp pos) (ab.trans ce.symm)
      rcases h with l|r
      · exact Or.inl l
      · exact Or.inr (Or.inl r)
    · have sum : a+b= -c+ -e := by field_simp at neg; linear_combination neg
      exact Or.inr (Or.inr (roots sum (by simpa using ab.trans ce.symm)))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold coordinate <;> ring

private theorem forward_iff (two : (2:F)≠0) (np : n≠0) (p : a*b=n) :
    coordinate n a b=coordinate n c e+1 ↔ a=b+c+e ∨ b=a+c+e := by
  have move : coordinate n a b=coordinate n c e+1 ↔
      n*(coordinate n a b-1)=n*coordinate n c e := by
    rw [mul_right_inj' np]; constructor <;> intro h <;> linear_combination h
  rw [move,gap two np p,midpoint np,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (s|s)
    · left; have eq := (div_left_inj' two).mp s; linear_combination eq
    · right; field_simp at s; linear_combination -s
  · rintro (h|h)
    · left; exact (div_left_inj' two).mpr (by linear_combination h)
    · right; field_simp; linear_combination -h

private theorem has_relation (h : Equivalent a b c e ∨ OneVsThree a b c e) : Relation a b c e := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(s|s|s|s)
  · exact ⟨true,true,false,false,by simp [signed]⟩
  · exact ⟨true,true,false,false,by simp [signed]⟩
  · exact ⟨true,true,true,true,by simp [signed]⟩
  · exact ⟨true,true,true,true,by simp [signed]⟩
  · exact ⟨true,false,false,false,by simp only [signed,Bool.false_eq_true,if_false,if_true]; linear_combination s⟩
  · exact ⟨true,false,true,true,by simp only [signed,Bool.false_eq_true,if_false,if_true]; linear_combination -s⟩
  · exact ⟨true,true,false,true,by simp only [signed,Bool.false_eq_true,if_false,if_true]; linear_combination -s⟩
  · exact ⟨true,true,true,false,by simp only [signed,Bool.false_eq_true,if_false,if_true]; linear_combination -s⟩

/-- All signed relations are loops or nearest neighbors in the coordinate. -/
theorem relation_iff (two : (2:F)≠0) (np : n≠0) (ab : a*b=n) (ce : c*e=n) :
    Relation a b c e ↔ coordinate n a b=coordinate n c e ∨
    coordinate n a b=coordinate n c e+1 ∨ coordinate n c e=coordinate n a b+1 := by
  rw [same_iff two np ab ce,forward_iff two np ab,forward_iff two np ce]
  have split : Relation a b c e ↔ Equivalent a b c e ∨ OneVsThree a b c e :=
    ⟨classify (ab.trans ce.symm),has_relation⟩
  rw [split]; unfold OneVsThree
  constructor <;> rintro (h|h) <;> first | exact Or.inl h | right
  · rcases h with h|h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (by linear_combination h))
  · rcases h with (h|h)|(h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))

end PrimeFactors.SignedRowCoordinates
