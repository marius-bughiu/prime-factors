import PrimeFactors.FactorSumPascalCoefficient
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! # Which factor residues can an odd-prime Pascal observation single out?

For a=2N in a finite field, the doubled observation at a prospective larger
factor x is x²−3x+2−a/x. Equal observations with distinct inputs produce
points on the public elliptic curve Y²+(3X+a)Y=X³. -/
namespace PrimeFactors.PascalReadingCurve
open Finset
open FactorSumPascalCoefficient
variable {F : Type*} [Field F]

def reading (a x : F) := x^2-3*x+2-a/x
def partner (a x y : F) := y^2+(x-3)*y+a/x
def curve (a : F) : WeierstrassCurve F := ⟨3,0,a,0,0⟩

theorem discriminant (a : F) : (curve a).Δ=27*a^3*(1-a) := by
  simp only [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem smooth (a : Fˣ) (regular : (a:F)≠1) (three : (3:F)≠0) : (curve (a:F)).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [discriminant,show (27:F)=3^3 by ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ three) (pow_ne_zero _ a.ne_zero)) (sub_ne_zero.mpr regular.symm)

/-- This uses the canonical residue, after reduction modulo the product. -/
theorem actual {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (unit : (q:F)≠0) :
    reading (2*(p:F)*q) (q:F)=2*(raw (p*q):F) := by
  have h := congrArg (fun n : ℕ => (n:F)) (raw_identity hp hq lt op oq bal)
  push_cast at h
  unfold reading
  rw [mul_div_cancel_right₀ _ unit]
  linear_combination -h

theorem collision (a x y : F) (hx : x≠0) (hy : y≠0) :
    reading a x=reading a y ↔ x=y ∨ partner a x y=0 := by
  have key : y*(reading a y-reading a x)=(y-x)*partner a x y := by
    unfold reading partner
    field_simp
    ring
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at key
    rcases mul_eq_zero.mp key.symm with hit|hit
    · exact Or.inl (sub_eq_zero.mp hit).symm
    · exact Or.inr hit
  · rintro (rfl|h)
    · rfl
    · rw [h,mul_zero] at key
      exact (sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hy)).symm

variable [Fintype F] [DecidableEq F]

noncomputable def companions (a x : F) := univ.filter (fun y : F => partner a x y=0)
noncomputable def fiber (a X : F) := univ.filter (fun Y : F => Y^2+(3*X+a)*Y=X^3)
noncomputable def singles (a : F) := univ.filter (fun x : Fˣ =>
  ∀ y : Fˣ, reading a (x:F)=reading a (y:F) → x=y)
noncomputable def branches (a : F) := univ.filter (fun x : Fˣ => (companions a x).card=1)
/-- Two points with X=0 and the point at infinity are added to the nonzero fibers. -/
noncomputable def pointCount (a : F) := 3+∑ X : Fˣ,(fiber a X).card

omit [Fintype F] [DecidableEq F] in
private theorem mate (a x y : F) (hy : partner a x y=0) :
    partner a x (3-x-y)=0 := by unfold partner at *; linear_combination hy

omit [Fintype F] [DecidableEq F] in
private theorem other (a x y z : F) (hy : partner a x y=0) (hz : partner a x z=0) :
    z=y ∨ z=3-x-y := by
  have h : (z-y)*(z+y+x-3)=0 := by unfold partner at hy hz; linear_combination hz-hy
  rcases mul_eq_zero.mp h with e|e
  · exact Or.inl (sub_eq_zero.mp e)
  · right; linear_combination e

theorem companion_bound (a x : F) : (companions a x).card≤2 := by
  classical
  by_cases h : (companions a x).Nonempty
  · obtain ⟨y,hy⟩ := h
    have incl : companions a x⊆{y,3-x-y} := by
      intro z hz
      simpa only [mem_insert,mem_singleton] using
        other a x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
    exact (card_le_card incl).trans (card_insert_le .. |>.trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp h]

omit [Fintype F] [DecidableEq F] in
private theorem nonzero_partner {a x y : F} (ha : a≠0) (hx : x≠0)
    (h : partner a x y=0) : y≠0 := by
  rintro rfl
  simp [partner,ha,hx] at h

/-- Except on the singular parameter and in characteristic three, a repeated
factor residue still has a different companion. -/
theorem single_iff {a : F} (ha : a≠0) (regular : a≠1) (three : (3:F)≠0)
    (x : Fˣ) : x∈singles a ↔ (companions a x).card=0 := by
  classical
  simp only [singles,mem_filter,mem_univ,true_and,card_eq_zero]
  constructor
  · intro unique
    apply eq_empty_of_forall_not_mem
    intro y hy
    have ident {w : F} (h : partner a x w=0) : (x:F)=w := by
      let v := Units.mk0 w (nonzero_partner ha x.ne_zero h)
      have e := unique v ((collision a x w x.ne_zero v.ne_zero).mpr (Or.inr h))
      exact congrArg Units.val e
    have h := (mem_filter.mp hy).2
    have e := ident h
    have e' := ident (mate a x y h)
    have one : (x:F)=1 := by
      apply (mul_left_cancel₀ three)
      linear_combination e'+e
    rw [←e,one] at h
    exact regular (by simp only [partner,one_pow,mul_one,div_one] at h; linear_combination h)
  · intro empty y eq
    rcases (collision a x y x.ne_zero y.ne_zero).mp eq with e|h
    · exact Units.ext e
    · have mem : (y:F)∈companions a x := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [empty] at mem

private noncomputable def flip (a : Fˣ) : Fˣ ≃ Fˣ where
  toFun x := -a/x
  invFun x := -a/x
  left_inv x := by simp
  right_inv x := by simp

/-- For X=−a/x, multiplying the companion coordinate y by −X gives the
Weierstrass ordinate Y. The inverse rescaling is defined on the entire fiber. -/
theorem fiber_card (a x : Fˣ) : (companions (a:F) x).card=(fiber (a:F) (flip a x)).card := by
  classical
  let X : F := (flip a x : Fˣ)
  have nx : X≠0 := (flip a x).ne_zero
  have rel : X*(x:F)=-(a:F) := by simp [X,flip,x.ne_zero]
  have algebra (y : F) : (-X*y)^2+(3*X+a)*(-X*y)-X^3=X^2*partner (a:F) x y := by
    unfold partner
    field_simp [x.ne_zero]
    linear_combination (-X*y*(x:F)-X^2)*rel
  have conv (y : F) : partner (a:F) x y=0 ↔ (-X*y)^2+(3*X+a)*(-X*y)=X^3 := by
    calc
      _ ↔ X^2*partner (a:F) x y=0 := by simp [nx]
      _ ↔ _ := by rw [←algebra]; exact sub_eq_zero
  apply card_bij' (fun y _ => -X*y) (fun Y _ => -Y/X)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(conv _).mp (mem_filter.mp hy).2⟩
  · intro Y hY
    apply mem_filter.mpr
    refine ⟨mem_univ _,(conv _).mpr ?_⟩
    rw [show -X*(-Y/X)=Y by field_simp]
    exact (mem_filter.mp hY).2
  · intro y _; field_simp
  · intro Y _; field_simp

/-- The excluded affine fiber consists of two distinct ordinates. -/
theorem zero_fiber (a : Fˣ) : fiber (a:F) 0={0,-(a:F)} := by
  ext y
  simp only [fiber,Finset.mem_filter,mem_univ,true_and,mul_zero,zero_add,zero_pow (by decide : 3≠0),
    mem_insert,mem_singleton]
  rw [show y^2+(a:F)*y=y*(y+a) by ring,mul_eq_zero]
  simp [eq_neg_iff_add_eq_zero]

theorem point_count (a : Fˣ) : pointCount (a:F)=3+∑ x : Fˣ,(companions (a:F) x).card := by
  classical
  have sum : (∑ x : Fˣ, (companions (a:F) x).card)=∑ x : Fˣ, (fiber (a:F) (flip a x)).card :=
    Finset.sum_congr rfl (fun x _ => fiber_card a x)
  have perm := (flip a).sum_comp (fun X : Fˣ => (fiber (a:F) X).card)
  unfold pointCount
  rw [sum,perm]

/-- The number of unit classes singled out by their reading can be counted
using only the curve of the public parameter a and its branch count. -/
theorem count (a : Fˣ) (regular : (a:F)≠1) (three : (3:F)≠0) :
    2*(singles (a:F)).card+(branches (a:F)).card+pointCount (a:F)
      =2*Fintype.card Fˣ+3 := by
  classical
  have per (x : Fˣ) :
      2*(if x∈singles (a:F) then 1 else 0)+(if x∈branches (a:F) then 1 else 0)
          +(companions (a:F) x).card=2 := by
    simp only [single_iff a.ne_zero regular three,branches,mem_filter,mem_univ,true_and]
    have h := companion_bound (a:F) (x:F)
    split_ifs <;> omega
  have total := congrArg (fun f : Fˣ → ℕ => ∑ x, f x) (funext per)
  dsimp only at total
  simp only [sum_add_distrib,←mul_sum,sum_ite_mem,inter_univ,univ_inter,sum_const,
    Nat.nsmul_eq_mul,mul_one,card_univ] at total
  rw [point_count]
  omega

end PrimeFactors.PascalReadingCurve
