import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The two central traces determine a norm-one cubic root multiset.
The cycles of the exponent action give two quadratic order constraints. -/
namespace PrimeFactors.CubicRootPermutation

variable {K : Type*} [Field K]

/-- Three roots, retaining their multiplicities. -/
def roots (a b c : K) : Multiset K := {a}+{b}+{c}

private def Arranges (a b c x y z : K) : Prop :=
  (x=a ∧ y=b ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
  (x=b ∧ y=a ∧ z=c) ∨ (x=b ∧ y=c ∧ z=a) ∨
  (x=c ∧ y=a ∧ z=b) ∨ (x=c ∧ y=b ∧ z=a)

private theorem pairs {a b c : K} (one : a*b*c=1) :
    a⁻¹+b⁻¹+c⁻¹=a*b+a*c+b*c := by
  have ha : a⁻¹=b*c:=inv_eq_of_mul_eq_one_right (by linear_combination one)
  have hb : b⁻¹=a*c:=inv_eq_of_mul_eq_one_right (by linear_combination one)
  have hc : c⁻¹=a*b:=inv_eq_of_mul_eq_one_right (by linear_combination one)
  rw [ha,hb,hc];ring

private theorem matching {a b c x y z : K} (one : a*b*c=1) (one' : x*y*z=1)
    (trace : x+y+z=a+b+c) (inverse : x⁻¹+y⁻¹+z⁻¹=a⁻¹+b⁻¹+c⁻¹) : Arranges a b c x y z := by
  rw [pairs one,pairs one'] at inverse
  have first : (x-a)*(x-b)*(x-c)=0:=by
    linear_combination x^2*trace-x*inverse+one'-one
  have two {k m n : K} (hx : x=k) (h : x+y+z=k+m+n) (both : x*y*z=k*m*n) :
      (y=m ∧ z=n) ∨ (y=n ∧ z=m) := by
    have nz : x≠0:=by rintro rfl;simp at one'
    have prod : y*z=m*n:=by
      apply mul_left_cancel₀ nz
      linear_combination both + m*n*(hx.symm)
    have sum : y+z=m+n:=by linear_combination h-hx
    have factor : (y-m)*(y-n)=0:=by linear_combination y*sum-prod
    rcases mul_eq_zero.mp factor with l|r
    · exact Or.inl ⟨sub_eq_zero.mp l,by linear_combination sum-l⟩
    · exact Or.inr ⟨sub_eq_zero.mp r,by linear_combination sum-r⟩
  rcases mul_eq_zero.mp first with ab|xc
  · rcases mul_eq_zero.mp ab with xa|xb
    · have h:=sub_eq_zero.mp xa
      rcases two h trace (one'.trans one.symm) with u|v
      · exact Or.inl ⟨h,u⟩
      · exact Or.inr (Or.inl ⟨h,v⟩)
    · have h:=sub_eq_zero.mp xb
      rcases two (m:=a) (n:=c) h (by linear_combination trace) (by linear_combination one'-one) with u|v
      · exact Or.inr (Or.inr (Or.inl ⟨h,u⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,v⟩)))
  · have h:=sub_eq_zero.mp xc
    rcases two (m:=a) (n:=b) h (by linear_combination trace) (by linear_combination one'-one) with u|v
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,u⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,v⟩))))

/-- For norm one the sum of inverses is the second elementary symmetric
coefficient. The equivalence holds also for repeated roots. -/
theorem coefficients_iff {a b c x y z : K} (one : a*b*c=1) (one' : x*y*z=1) :
    (x+y+z=a+b+c ∧ x⁻¹+y⁻¹+z⁻¹=a⁻¹+b⁻¹+c⁻¹) ↔ roots x y z=roots a b c := by
  constructor
  · rintro ⟨f,g⟩
    rcases matching one one' f g with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp only [roots,add_comm,add_left_comm,add_assoc]
  · intro h
    exact ⟨by simpa only [roots,Multiset.sum_add,Multiset.sum_singleton] using congrArg Multiset.sum h,
      by simpa [roots,add_assoc] using congrArg (fun s : Multiset K=>(s.map Inv.inv).sum) h⟩

omit [Field K] in
private theorem all_of_three {a b c : K} {P : K→Prop} (A : P a) (B : P b) (C : P c) :
    ∀ x∈roots a b c, P x := by
  intro x hx;simp only [roots,Multiset.mem_add,Multiset.mem_singleton] at hx
  rcases hx with (rfl|rfl)|rfl <;> assumption

private theorem fixed {x : K} {j : ℕ} (jp : 0<j) (xn : x≠0) (fix : x^j=x) :
    orderOf x∣j-1 := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply mul_right_cancel₀ xn
  rw [←pow_succ,Nat.sub_add_cancel jp,fix,one_mul]

private theorem transposed {x y : K} {q : ℕ} (qp : 0<q) (xn : x≠0)
    (xy : x^q=y) (yx : y^q=x) : orderOf x∣q^2-1 := by
  apply fixed (pow_pos qp _) xn
  rw [sq,pow_mul,xy,yx]

private theorem rotated {x y z : K} {q : ℕ} (norm : x*y*z=1) (xy : x^q=y) (yz : y^q=z) :
    orderOf x∣q^2+q+1 := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [pow_succ,pow_add,sq,pow_mul,xy,yz]
  linear_combination norm

/-- Either there is a fixed root and every root returns in two steps, or
every root order divides the smaller norm-one three-cycle exponent. -/
theorem order_alternative {a b c : K} {q : ℕ} (qp : 0<q) (one : a*b*c=1)
    (trace : a^q+b^q+c^q=a+b+c) (inverse : (a^q)⁻¹+(b^q)⁻¹+(c^q)⁻¹=a⁻¹+b⁻¹+c⁻¹) :
    ((∃x∈roots a b c, orderOf x∣q-1) ∧ (∀x∈roots a b c, orderOf x∣q^2-1)) ∨
      (∀x∈roots a b c, orderOf x∣q^2+q+1) := by
  have norm : a^q*b^q*c^q=1:=by rw [←mul_pow,←mul_pow,one,one_pow]
  have A : a≠0:=by rintro rfl;simp at one
  have B : b≠0:=by rintro rfl;simp at one
  have C : c≠0:=by rintro rfl;simp at one
  rcases matching one norm trace inverse with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact Or.inl ⟨⟨a,by simp [roots],fixed qp A x⟩,
      all_of_three (transposed qp A x x) (transposed qp B y y) (transposed qp C z z)⟩
  · exact Or.inl ⟨⟨a,by simp [roots],fixed qp A x⟩,
      all_of_three (transposed qp A x x) (transposed qp B y z) (transposed qp C z y)⟩
  · exact Or.inl ⟨⟨c,by simp [roots],fixed qp C z⟩,
      all_of_three (transposed qp A x y) (transposed qp B y x) (transposed qp C z z)⟩
  · exact Or.inr (all_of_three (rotated one x y)
      (rotated (by linear_combination one) y z) (rotated (by linear_combination one) z x))
  · exact Or.inr (all_of_three (rotated (by linear_combination one) x z)
      (rotated (by linear_combination one) y x) (rotated (by linear_combination one) z y))
  · exact Or.inl ⟨⟨b,by simp [roots],fixed qp B y⟩,
      all_of_three (transposed qp A x z) (transposed qp B y y) (transposed qp C z x)⟩

private theorem common_multiple {q : ℕ} (qp : 0<q) :
    q^2-1∣q^6-1 ∧ q^2+q+1∣q^6-1 := by
  rcases q with _|k
  · omega
  · constructor
    · refine ⟨(k+1)^4+(k+1)^2+1,?_⟩
      have square : (k+1)^2-1=k^2+2*k:=by
        have h : (k+1)^2=k^2+2*k+1:=by ring
        omega
      rw [square,Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega) : 1≤(k+1)^6)];ring
    · refine ⟨k*((k+1)^3+1),?_⟩
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega) : 1≤(k+1)^6)];ring

/-- All the local orders divide the single universally valid exponent. -/
theorem order_six {a b c : K} {q : ℕ} (qp : 0<q) (one : a*b*c=1)
    (trace : a^q+b^q+c^q=a+b+c) (inverse : (a^q)⁻¹+(b^q)⁻¹+(c^q)⁻¹=a⁻¹+b⁻¹+c⁻¹) :
    ∀x∈roots a b c, orderOf x∣q^6-1 := by
  intro x hx
  rcases order_alternative qp one trace inverse with ⟨_,two⟩|three
  · exact (two x hx).trans (common_multiple qp).1
  · exact (three x hx).trans (common_multiple qp).2

end PrimeFactors.CubicRootPermutation
