import PrimeFactors.BilinearProductProjection
import Mathlib.Algebra.QuadraticDiscriminant

/-! Exact product feasibility, including rank-one coordinate systems. -/
namespace PrimeFactors.BilinearProductSlices

open BilinearRelationIntersection BilinearProductProjection
open scoped Classical

variable {K : Type*} [Field K]

/-- The extra square in the product-coordinate discriminant is exactly the
square of the Cramer determinant. At nonzero determinant both projections
have the same square class. This identity already holds over the integers. -/
theorem discriminant {A : Type*} [CommRing A] (f g : Form A) :
    let h:=chart f g
    let c:=quad h
    discrim c.a c.b c.c=h.m^2*discrim (leading f g) (linear f g) (constant f g) := by
  dsimp only [discrim,chart,quad,leading,linear,constant];ring

/-- In a singular coordinate system, compatibility fixes a linear condition
on t. A square test is still necessary to realize the two coordinates. -/
theorem singular_iff [NeZero (2:K)] {f g : Form K} (hm : (chart f g).m=0)
    (fx : f 2≠0) (fy : f 3≠0) {t : K} (ht : t≠0) :
    (∃x y, Common f g x y ∧ x*y=t) ↔
    (chart f g).x₀+(chart f g).x₁*t=0 ∧ IsSquare (discrim (f 2) (f 0+f 1*t) (f 3*t)) := by
  constructor
  · rintro ⟨x,y,fit,rfl⟩
    have u:=(cramer fit).1
    have F:=fit.1
    unfold eval at F
    refine ⟨by simpa only [hm,zero_mul] using u.symm,?_⟩
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨_,discrim_eq_sq_of_quadratic_eq_zero (x:=x) (by linear_combination x*F)⟩
  · rintro ⟨cons,sq⟩
    obtain ⟨x,hit⟩:=exists_quadratic_eq_zero fx sq
    have nz : x≠0:=by rintro rfl;simp [fy,ht] at hit
    let y:=t/x
    have prod : x*y=t:=by dsimp only [y];field_simp
    have F : eval f x y=0 := by
      apply (mul_eq_zero.mp (show x*eval f x y=0 from ?_)).resolve_left nz
      dsimp only [eval];rw [←prod] at hit;linear_combination hit
    refine ⟨x,y,⟨F,?_⟩,prod⟩
    apply (mul_eq_zero.mp (show f 3*eval g x y=0 from ?_)).resolve_left fy
    dsimp only [chart] at hm cons;dsimp only [eval] at F ⊢
    rw [←prod] at cons
    linear_combination g 3*F+cons-x*hm

/-- The nonzero raw ending and product, together with the rows, suffice to
decide membership in the algebraic projection without enumerating x or y. -/
theorem raw_iff [NeZero (2:K)] {f g : Form K} (fx : f 2≠0) (fy : f 3≠0) {a n : K}
    (an : a≠0) (nn : n≠0) :
    (∃x y, Common f g x y ∧ a^2*(x*y)=n) ↔
    let h:=chart f g
    let t:=n/a^2
    if h.m≠0 then raw (quad h) n a=0 else
      h.x₀+h.x₁*t=0 ∧ IsSquare (discrim (f 2) (f 0+f 1*t) (f 3*t)) := by
  let t:=n/a^2
  have p : ∀u : K,a^2*u=n ↔ u=t:=fun u=>by dsimp [t];rw [eq_div_iff (pow_ne_zero _ an),mul_comm]
  simp_rw [p]
  have big : a^4*value (quad (chart f g)) t=raw (quad (chart f g)) n a := by
    dsimp only [t,raw,value];field_simp;ring
  split_ifs with hm
  · constructor
    · rintro ⟨x,y,pt⟩;rw [←big,((fiber hm t x y).mp pt).1,mul_zero]
    · intro root;rw [←big] at root
      have hit:=(mul_eq_zero.mp root).resolve_left (pow_ne_zero _ an)
      exact ⟨_,_,(fiber hm t _ _).mpr ⟨hit,rfl,rfl⟩⟩
  · exact singular_iff (not_not.mp hm) fx fy (div_ne_zero nn (pow_ne_zero _ an))

end PrimeFactors.BilinearProductSlices
