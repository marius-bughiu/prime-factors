import PrimeFactors.OddPrefixShiftKernel

/-! Four signed endings can sum to zero. At fixed product an even number of
minus signs already identifies the two pairs; an odd number puts one ending
at the sum of the other three. -/
namespace PrimeFactors.OddGridSignedRelation

open OddPrefixShiftKernel

/-- The first sign can be fixed positive by negating the whole relation. -/
def signed {R : Type*} [Neg R] (positive : Bool) (x : R) := if positive then x else -x

def Relation {R : Type*} [AddCommGroup R] (a b c e : R) :=
  ∃ sa sb sc se : Bool, signed sa a+signed sb b+signed sc c+signed se e=0

def OneVsThree {R : Type*} [AddCommGroup R] (a b c e : R) :=
  a=b+c+e ∨ b=a+c+e ∨ c=a+b+e ∨ e=a+b+c

private theorem roots {F : Type*} [Field F] {a b c e : F} (s : a+b=c+e) (p : a*b=c*e) :
    (a=c ∧ b=e) ∨ (a=e ∧ b=c) := by
  have split : (a-c)*(a-e)=0 := by linear_combination a*s-p
  rcases mul_eq_zero.mp split with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h,by linear_combination s-h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h,by linear_combination s-h⟩

private theorem sums {F : Type*} [Field F] {a b c e : F} (prod : a*b=c*e)
    (s : a+b=c+e ∨ a+b= -c-e ∨ a-b=c-e ∨ a-b=e-c) : Equivalent a b c e := by
  rcases s with h|h|h|h
  · rcases roots h prod with x|y
    · exact Or.inl x
    · exact Or.inr (Or.inl y)
  · have eq := roots (a:=a) (b:=b) (c:=-c) (e:=-e) (by linear_combination h) (by linear_combination prod)
    exact Or.inr (Or.inr eq)
  · rcases roots (a:=a) (b:=-b) (c:=c) (e:=-e) (by linear_combination h) (by linear_combination -prod) with x|y
    · exact Or.inl ⟨x.1,neg_injective x.2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨y.1,by linear_combination -y.2⟩))
  · rcases roots (a:=a) (b:=-b) (c:=e) (e:=-c) (by linear_combination h) (by linear_combination -prod) with x|y
    · exact Or.inr (Or.inl ⟨x.1,neg_injective x.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨y.1,by linear_combination -y.2⟩))

private theorem normalize {R : Type*} [AddCommGroup R] {a b c e : R} (rel : Relation a b c e) :
    ∃ sb sc se : Bool, a+signed sb b+signed sc c+signed se e=0 := by
  obtain ⟨sa,sb,sc,se,h⟩ := rel
  cases sa with
  | true => exact ⟨sb,sc,se,h⟩
  | false =>
    refine ⟨!sb,!sc,!se,?_⟩
    have neg (s : Bool) (x : R) : signed (!s) x= -signed s x := by cases s <;> simp [signed]
    simp only [neg]; change -a+signed sb b+signed sc c+signed se e=0 at h
    abel_nf at h ⊢
    exact neg_eq_zero.mp (by convert h using 1; abel)

/-- A signed zero sum exhausts the two possibilities at a fixed field product. -/
theorem classify {F : Type*} [Field F] {a b c e : F} (p : a*b=c*e) (r : Relation a b c e) :
    Equivalent a b c e ∨ OneVsThree a b c e := by
  obtain ⟨sb,sc,se,s⟩ := normalize r
  cases sb <;> cases sc <;> cases se <;> simp only [signed,if_true,Bool.false_eq_true,if_false] at s
  · exact Or.inr (Or.inl (by linear_combination s))
  · exact Or.inl (sums p (Or.inr (Or.inr (Or.inl (by linear_combination s)))))
  · exact Or.inl (sums p (Or.inr (Or.inr (Or.inr (by linear_combination s)))))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination -s)))
  · exact Or.inl (sums p (Or.inl (by linear_combination s)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -s))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination -s))))
  · exact Or.inl (sums p (Or.inr (Or.inl (by linear_combination s))))

end PrimeFactors.OddGridSignedRelation
