import PrimeFactors.BilinearRelationIntersection
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Vanishing coordinate resultants and cutting a common ruling -/

namespace PrimeFactors.BilinearResultantRulings

open Finset BilinearRelationIntersection
open Polynomial hiding eval
open scoped Classical

variable {K : Type*} [Field K]

private theorem eval_res {f g : Form K} (x : K) :
    (eliminant f g).eval x=constant f g+linear f g*x+leading f g*x^2 := by simp [eliminant]

theorem fixed_right_iff (f : Form K) (t : K) :
    (∀x, eval f x t=0) ↔ f 0+f 3*t=0 ∧ f 2+f 1*t=0 := by
  constructor
  · intro h
    have a:=h 0; have b:=h 1; unfold eval at a b
    constructor
    · linear_combination a
    · linear_combination b-a
  · rintro ⟨a,b⟩ x; unfold eval; linear_combination a+x*b

theorem fixed_left_iff (f : Form K) (t : K) :
    (∀y, eval f t y=0) ↔ f 0+f 2*t=0 ∧ f 3+f 1*t=0 := by
  constructor
  · intro h
    have a:=h 0; have b:=h 1; unfold eval at a b
    constructor
    · linear_combination a
    · linear_combination b-a
  · rintro ⟨a,b⟩ y; unfold eval; linear_combination a+y*b

/-- An identically zero x-resultant detects exactly a horizontal common
line, whenever the first form has a nonzero xy term and the rows are independent. -/
theorem zero_iff_horizontal {f g : Form K} (mixed : f 1≠0) (ind : Independent f g) :
    eliminant f g=0 ↔ ∃t,RightLine f g t := by
  constructor
  · intro zero
    let T:=f 0*g 1-g 0*f 1
    let M:=f 3*g 1-g 3*f 1
    have noL : leading f g=0 := by
      have h:=congrArg (fun F : K[X]=>F.coeff 2) zero
      simpa [eliminant,coeff_C,coeff_C_mul] using h
    have noB : linear f g=0 := by
      have h:=congrArg (fun F : K[X]=>F.coeff 1) zero
      simpa [eliminant,coeff_C,coeff_C_mul] using h
    have nz : M≠0 := by
      intro mz
      have tz : T=0 := by
        apply (mul_eq_zero.mp (show f 1*T=0 by
          dsimp [T]
          dsimp [M] at mz
          dsimp [linear] at noB
          dsimp [leading] at noL
          linear_combination f 1*noB+f 2*mz-f 3*noL)).resolve_left mixed
      apply (dependent_iff f g).mpr _ ind
      right; refine ⟨g 1/f 1,?_⟩
      intro i
      have same : f i*g 1=g i*f 1 := by
        have index : i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
        rcases index with rfl|rfl|rfl|rfl
        · exact sub_eq_zero.mp tz
        · exact mul_comm _ _
        · exact sub_eq_zero.mp noL
        · exact sub_eq_zero.mp mz
      field_simp; linear_combination -same
    refine ⟨-T/M,?_⟩; intro x y
    constructor
    · intro p; apply (eq_div_iff nz).mpr
      have cut:=affine_constraint p; rw [noL] at cut
      change T+0*x+M*y=0 at cut; linear_combination cut
    · rintro rfl
      have root : constant f g+linear f g*x+leading f g*x^2=0 := by rw [←eval_res x,zero,eval_zero]
      have cut : T+leading f g*x+M*(-T/M)=0 := by rw [noL]; field_simp; ring
      dsimp [T,M,leading] at cut
      dsimp [constant,linear,leading] at root
      constructor
      · apply (mul_eq_zero.mp (show M*eval f x (-T/M)=0 by
          dsimp [M,eval];linear_combination (f 1*x+f 3)*cut-f 1*root)).resolve_left nz
      · apply (mul_eq_zero.mp (show M*eval g x (-T/M)=0 by
          dsimp [M,eval];linear_combination (g 1*x+g 3)*cut-g 1*root)).resolve_left nz
  · rintro ⟨t,line⟩
    obtain ⟨a,b⟩:=(fixed_right_iff f t).mp (fun x=>((line x t).mpr rfl).1)
    obtain ⟨c,d⟩:=(fixed_right_iff g t).mp (fun x=>((line x t).mpr rfl).2)
    have A : constant f g=0 := by dsimp [constant]; linear_combination g 3*a-f 3*c
    have B : linear f g=0 := by dsimp [linear]; linear_combination g 1*a+g 3*b-f 1*c-f 3*d
    have C : leading f g=0 := by dsimp [leading];linear_combination g 1*b-f 1*d
    simp [eliminant,A,B,C]

/-- On a fixed vertical line, one supplied solution and a third relation
which fails somewhere on that line give an explicit unique y-coordinate. -/
theorem vertical_cut {h : Form K} {t y : K} (off : ¬∀ Y,eval h t Y=0) (on : eval h t y=0) :
    h 3+h 1*t≠0 ∧ y= -(h 0+h 2*t)/(h 3+h 1*t) := by
  have nz : h 3+h 1*t≠0 := by
    intro z; apply off; apply (fixed_left_iff h t).mpr; refine ⟨?_,z⟩
    unfold eval at on; linear_combination on-y*z
  refine ⟨nz,(eq_div_iff nz).mpr ?_⟩
  unfold eval at on;linear_combination on

theorem horizontal_cut {h : Form K} {t x : K} (off : ¬∀ X,eval h X t=0) (on : eval h x t=0) :
    h 2+h 1*t≠0 ∧ x= -(h 0+h 3*t)/(h 2+h 1*t) := by
  have nz : h 2+h 1*t≠0 := by
    intro z; apply off; apply (fixed_right_iff h t).mpr; refine ⟨?_,z⟩
    unfold eval at on; linear_combination on-x*z
  refine ⟨nz,(eq_div_iff nz).mpr ?_⟩
  unfold eval at on;linear_combination on

theorem third_on_vertical {f g h : Form K} {t : K} (line : LeftLine f g t)
    (off : ¬∀Y,eval h t Y=0) (S : Finset (K×K))
    (inside : ∀z∈S, Common f g z.1 z.2 ∧ eval h z.1 z.2=0) : S.card≤1 := by
  apply card_le_one.mpr; intro a ha b hb
  obtain ⟨p,hp⟩:=inside _ ha; obtain ⟨q,hq⟩:=inside _ hb
  have ax:=(line _ _).mp p; have bx:=(line _ _).mp q
  rw [ax] at hp;rw [bx] at hq
  exact Prod.ext (ax.trans bx.symm) ((vertical_cut off hp).2.trans (vertical_cut off hq).2.symm)

theorem third_on_horizontal {f g h : Form K} {t : K} (line : RightLine f g t)
    (off : ¬∀X,eval h X t=0) (S : Finset (K×K))
    (inside : ∀z∈S, Common f g z.1 z.2 ∧ eval h z.1 z.2=0) : S.card≤1 := by
  apply card_le_one.mpr; intro a ha b hb
  obtain ⟨p,hp⟩:=inside _ ha; obtain ⟨q,hq⟩:=inside _ hb
  have ay:=(line _ _).mp p; have by':=(line _ _).mp q
  rw [ay] at hp;rw [by'] at hq
  exact Prod.ext ((horizontal_cut off hp).2.trans (horizontal_cut off hq).2.symm) (ay.trans by'.symm)


noncomputable def delta {A : Type*} [CommRing A] (f g : Form A) :=
  discrim (leading f g) (linear f g) (constant f g)

/-- Exchanging coordinates preserves the full integer discriminant. -/
theorem delta_transpose {A : Type*} [CommRing A] (f g : Form A) :
    delta (transpose f) (transpose g)=delta f g := by
  dsimp [delta,discrim,transpose,leading,linear,constant]; ring

noncomputable def liftY (f g : Form K) (x : K) :=
  -((f 0*g 1-g 0*f 1)+leading f g*x)/(f 3*g 1-g 3*f 1)

/-- Every root gives a common point whenever the affine constraint has a
nonzero y coefficient. No extra roots from clearing denominators remain. -/
theorem correspondence {f g : Form K} (M : f 3*g 1-g 3*f 1≠0) (x y : K) :
    Common f g x y ↔
      (leading f g*(x*x)+linear f g*x+constant f g=0 ∧ y=liftY f g x) := by
  constructor
  · intro pt; have rt:=(root pt).1; change (eliminant f g).eval x=0 at rt
    rw [eval_res] at rt
    exact ⟨by linear_combination rt,(eq_div_iff M).mpr (by linear_combination affine_constraint pt)⟩
  · rintro ⟨rt,rfl⟩
    have cut : (f 0*g 1-g 0*f 1)+leading f g*x+(f 3*g 1-g 3*f 1)*liftY f g x=0 := by
      unfold liftY; field_simp; ring
    dsimp [constant,linear,leading] at rt cut
    constructor
    · apply (mul_eq_zero.mp (show (f 3*g 1-g 3*f 1)*eval f x (liftY f g x)=0 by
        dsimp only [eval]; linear_combination (f 1*x+f 3)*cut-f 1*rt)).resolve_left M
    · apply (mul_eq_zero.mp (show (f 3*g 1-g 3*f 1)*eval g x (liftY f g x)=0 by
        dsimp only [eval]; linear_combination (g 1*x+g 3)*cut-g 1*rt)).resolve_left M

noncomputable def commonPoints [Fintype K] (f g : Form K) : Finset (K×K) := by
  classical exact univ.filter (fun z=>Common f g z.1 z.2)

/-- With both leading terms nonzero and characteristic different from two,
the exact number of common affine points is determined by one discriminant. -/
theorem exact_count [Fintype K] [NeZero (2:K)] {f g : Form K}
    (L : leading f g≠0) (M : f 3*g 1-g 3*f 1≠0) :
    (commonPoints f g).card=(if delta f g=0 then 1 else if IsSquare (delta f g) then 2 else 0) := by
  classical
  by_cases sqr : IsSquare (delta f g)
  · obtain ⟨s,e⟩:=sqr
    let l:=(-linear f g+s)/(2*leading f g)
    let r:=(-linear f g-s)/(2*leading f g)
    have lift : commonPoints f g={(l,liftY f g l),(r,liftY f g r)} := by
      ext z
      simp only [commonPoints,mem_filter,mem_univ,true_and,correspondence M,
        quadratic_eq_zero_iff L e,mem_insert,mem_singleton,Prod.mk.injEq]
      obtain ⟨x,y⟩:=z
      dsimp only [Prod.fst,Prod.snd,l,r]
      constructor
      · rintro ⟨(rfl|rfl),rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (eq|eq)
        · exact ⟨Or.inl (congrArg Prod.fst eq),by cases eq; rfl⟩
        · exact ⟨Or.inr (congrArg Prod.fst eq),by cases eq; rfl⟩
    rw [lift]
    by_cases zero : s=0
    · subst s; simp [e,l,r]
    · have diff : l≠r := by
        intro same
        have den:=mul_ne_zero (NeZero.ne (2:K)) L
        have z : -linear f g+s= -linear f g-s:=(div_left_inj' den).mp same
        have contra : (2:K)*s=0:=by linear_combination z
        exact zero ((mul_eq_zero.mp contra).resolve_left (NeZero.ne _))
      have sep : (l,liftY f g l)≠(r,liftY f g r):=fun eq=>diff (congrArg Prod.fst eq)
      rw [card_pair sep,if_neg (by rw [e];exact mul_ne_zero zero zero),if_pos ⟨s,e⟩]
  · have nz : delta f g≠0:=fun e=>sqr (by rw [e];exact IsSquare.zero)
    have empty : commonPoints f g=∅:=eq_empty_iff_forall_not_mem.mpr (by
      intro z hz
      have pt:=(mem_filter.mp hz).2
      have e:=discrim_eq_sq_of_quadratic_eq_zero ((correspondence M z.1 z.2).mp pt).1
      exact sqr ((isSquare_iff_exists_sq _).mpr ⟨_,e⟩))
    simp [empty,nz,sqr]

end PrimeFactors.BilinearResultantRulings
