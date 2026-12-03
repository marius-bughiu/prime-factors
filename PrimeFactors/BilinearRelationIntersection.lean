import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Two relations among 1, xy, x and y -/

namespace PrimeFactors.BilinearRelationIntersection

open Finset Polynomial

abbrev Form (K : Type*) := Fin 4 → K

/-- Coefficients multiply 1, xy, x, y in that order. -/
noncomputable def eval {K : Type*} [CommRing K] (f : Form K) (x y : K) :=
  f 0+f 1*x*y+f 2*x+f 3*y

def Common {K : Type*} [CommRing K] (f g : Form K) (x y : K) :=
  eval f x y=0 ∧ eval g x y=0

def Independent {K : Type*} [CommRing K] (f g : Form K) :=
  ∃ i j : Fin 4, f i*g j≠f j*g i

def LeftLine {K : Type*} [CommRing K] (f g : Form K) (s : K) :=
  ∀ x y, Common f g x y ↔ x=s

def RightLine {K : Type*} [CommRing K] (f g : Form K) (s : K) :=
  ∀ x y, Common f g x y ↔ y=s

/-- Counts arbitrary finite subsets, so infinite fields also fit the statement. -/
def AtMost {K : Type*} [CommRing K] (f g : Form K) (n : ℕ) :=
  ∀ S : Finset (K×K), (∀ z∈S, Common f g z.1 z.2) → S.card≤n

theorem dependent_iff {K : Type*} [Field K] (f g : Form K) :
    ¬Independent f g ↔ (∀i, f i=0) ∨ ∃ t, ∀i, g i=t*f i := by
  constructor
  · intro no
    by_cases zero : ∀i,f i=0
    · exact Or.inl zero
    · push_neg at zero; obtain ⟨i,pivot⟩:=zero
      refine Or.inr ⟨g i/f i,fun j=>?_⟩
      have m : f i*g j=f j*g i := by by_contra bad; exact no ⟨i,j,bad⟩
      field_simp; linear_combination m
  · rintro (zero|⟨t,scale⟩) ⟨i,j,bad⟩
    · exact bad (by simp [zero])
    · exact bad (by rw [scale i,scale j];ring)

noncomputable def constant {K : Type*} [CommRing K] (f g : Form K) := f 0*g 3-g 0*f 3
noncomputable def linear {K : Type*} [CommRing K] (f g : Form K) := f 0*g 1+f 2*g 3-g 0*f 1-g 2*f 3
noncomputable def leading {K : Type*} [CommRing K] (f g : Form K) := f 2*g 1-g 2*f 1

noncomputable def eliminant {K : Type*} [CommRing K] (f g : Form K) : K[X] :=
  C (constant f g)+C (linear f g)*X+C (leading f g)*X^2

noncomputable def transpose {K : Type*} (f : Form K) : Form K := ![f 0,f 1,f 3,f 2]

theorem root {K : Type*} [CommRing K] {f g : Form K} {x y : K} (p : Common f g x y) :
    (eliminant f g).IsRoot x ∧ (eliminant (transpose f) (transpose g)).IsRoot y := by
  obtain ⟨a,b⟩:=p
  unfold eval at a b
  simp only [IsRoot,eliminant,Polynomial.eval_add,eval_C,eval_mul,eval_X,eval_pow,
    constant,linear,leading,transpose,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  constructor
  · linear_combination (g 3+g 1*x)*a-(f 3+f 1*x)*b
  · linear_combination (g 2+g 1*y)*a-(f 2+f 1*y)*b

private theorem coeff_two {K : Type*} [CommRing K] (f g : Form K) :
    (eliminant f g).coeff 2=leading f g := by simp [eliminant,coeff_C,coeff_C_mul]

theorem degree_bound {K : Type*} [CommRing K] (f g : Form K) :
    (eliminant f g).natDegree≤2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
  simp [eliminant,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,show n≠0 by omega,show n≠1 by omega,show (1:ℕ)≠n by omega,
    show n≠2 by omega,show (2:ℕ)≠n by omega]

/-- The two xy coefficients cancel, leaving one affine equation in x and y. -/
theorem affine_constraint {K : Type*} [CommRing K] {f g : Form K} {x y : K} (p : Common f g x y) :
    (f 0*g 1-g 0*f 1)+leading f g*x+(f 3*g 1-g 3*f 1)*y=0 := by
  obtain ⟨a,b⟩:=p; unfold eval at a b; unfold leading
  linear_combination g 1*a-f 1*b

private theorem singleton_bound {K : Type*} [CommRing K] {f g : Form K} {x y : K}
    (only : ∀X Y, Common f g X Y→X=x ∧ Y=y) : AtMost f g 2 := by
  classical
  intro S inside
  have sub : S⊆{(x,y)} := by
    intro z hz; obtain ⟨a,b⟩:=only _ _ (inside _ hz); exact mem_singleton.mpr (Prod.ext a b)
  exact (card_le_card sub).trans (by simp)

private theorem free_y {K : Type*} [Field K] {f g : Form K} {x y : K}
    (p : Common f g x y) (fixed : ∀X Y,Common f g X Y→X=x) :
    LeftLine f g x ∨ AtMost f g 2 := by
  by_cases flat : f 1*x+f 3=0 ∧ g 1*x+g 3=0
  · left; intro X Y
    refine ⟨fun h=>fixed _ _ h,?_⟩
    rintro rfl
    obtain ⟨a,b⟩:=p; obtain ⟨c,d⟩:=flat
    unfold Common eval at *; constructor
    · linear_combination a+(Y-y)*c
    · linear_combination b+(Y-y)*d
  · right; apply singleton_bound (x:=x) (y:=y)
    intro X Y pt
    obtain rfl : X=x:=fixed X Y pt
    refine ⟨rfl,?_⟩
    obtain ⟨a,b⟩:=p; obtain ⟨c,d⟩:=pt
    unfold eval at *
    by_contra diff
    apply flat; constructor
    · exact (mul_eq_zero.mp (show (f 1*X+f 3)*(Y-y)=0 by linear_combination c-a)).resolve_right (sub_ne_zero.mpr diff)
    · exact (mul_eq_zero.mp (show (g 1*X+g 3)*(Y-y)=0 by linear_combination d-b)).resolve_right (sub_ne_zero.mpr diff)

private theorem free_x {K : Type*} [Field K] {f g : Form K} {x y : K}
    (p : Common f g x y) (fixed : ∀X Y,Common f g X Y→Y=y) :
    RightLine f g y ∨ AtMost f g 2 := by
  by_cases flat : f 1*y+f 2=0 ∧ g 1*y+g 2=0
  · left; intro X Y
    refine ⟨fun h=>fixed _ _ h,?_⟩
    rintro rfl
    obtain ⟨a,b⟩:=p; obtain ⟨c,d⟩:=flat
    unfold Common eval at *; constructor
    · linear_combination a+(X-x)*c
    · linear_combination b+(X-x)*d
  · right; apply singleton_bound (x:=x) (y:=y)
    intro X Y pt
    obtain rfl : Y=y:=fixed X Y pt
    refine ⟨?_,rfl⟩
    obtain ⟨a,b⟩:=p; obtain ⟨c,d⟩:=pt
    unfold eval at *
    by_contra diff
    apply flat; constructor
    · exact (mul_eq_zero.mp (show (f 1*Y+f 2)*(X-x)=0 by linear_combination c-a)).resolve_right (sub_ne_zero.mpr diff)
    · exact (mul_eq_zero.mp (show (g 1*Y+g 2)*(X-x)=0 by linear_combination d-b)).resolve_right (sub_ne_zero.mpr diff)

private theorem generic_count {K : Type*} [Field K] {f g : Form K} (L : leading f g≠0)
    (M : f 3*g 1-g 3*f 1≠0) : AtMost f g 2 := by
  classical
  intro S inside
  have poly : eliminant f g≠0 := by
    intro zero; apply L; rw [←coeff_two f g,zero,coeff_zero]
  have sub : S.image Prod.fst⊆(eliminant f g).roots.toFinset := by
    intro x hx; obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots poly).mpr (root (inside z hz)).1)
  have unique : Set.InjOn (Prod.fst : K×K→K) (S : Set (K×K)) := by
    intro a ha b hb eq
    have a':=affine_constraint (inside a ha)
    have b':=affine_constraint (inside b hb)
    apply Prod.ext eq
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (f 3*g 1-g 3*f 1)*(a.2-b.2)=0 by rw [eq] at a';linear_combination a'-b')).resolve_left M
  have bound:=card_le_card sub
  rw [card_image_of_injOn unique] at bound
  exact bound.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_bound f g)))


def Alternatives {K : Type*} [CommRing K] (f g : Form K) :=
  AtMost f g 2 ∨ (∃ x,LeftLine f g x) ∨ ∃ y,RightLine f g y

private theorem with_pivot {K : Type*} [Field K] {f g : Form K} (fb : f 1≠0)
    (ind : Independent f g) {x y : K} (pt : Common f g x y) : Alternatives f g := by
  let L:=leading f g
  let M:=f 3*g 1-g 3*f 1
  let T:=f 0*g 1-g 0*f 1
  have cut {X Y : K} (p : Common f g X Y) : T+L*X+M*Y=0:=affine_constraint p
  have apart : L≠0 ∨ M≠0 := by
    by_contra! same
    have tz : T=0:=by simpa only [same.1,same.2,zero_mul,add_zero] using cut pt
    apply (dependent_iff f g).mpr _ ind
    right; refine ⟨g 1/f 1,?_⟩
    intro i
    have minors (j : Fin 4) : f j*g 1=g j*f 1 := by
      fin_cases j
      · exact sub_eq_zero.mp tz
      · exact mul_comm _ _
      · exact sub_eq_zero.mp same.1
      · exact sub_eq_zero.mp same.2
    field_simp; linear_combination -(minors i)
  by_cases left : L=0
  · have right:=apart.resolve_left (not_not.mpr left)
    have fixed (X Y : K) (p : Common f g X Y) : Y=y := by
      apply sub_eq_zero.mp; apply (mul_eq_zero.mp (show M*(Y-y)=0 by
        have a:=cut p;have b:=cut pt;rw [left] at a b;linear_combination a-b)).resolve_left right
    rcases free_x pt fixed with line|few
    · exact Or.inr (Or.inr ⟨y,line⟩)
    · exact Or.inl few
  · by_cases right : M=0
    · have fixed (X Y : K) (p : Common f g X Y) : X=x := by
        apply sub_eq_zero.mp; apply (mul_eq_zero.mp (show L*(X-x)=0 by
          have a:=cut p;have b:=cut pt;rw [right] at a b;linear_combination a-b)).resolve_left left
      rcases free_y pt fixed with line|few
      · exact Or.inr (Or.inl ⟨x,line⟩)
      · exact Or.inl few
    · exact Or.inl (generic_count left right)

private theorem affine_pair {K : Type*} [Field K] {f g : Form K} (fb : f 1=0) (gb : g 1=0)
    (ind : Independent f g) {x y : K} (pt : Common f g x y) : AtMost f g 2 := by
  obtain ⟨fxy,gxy⟩:=pt
  simp only [eval,fb,gb,zero_mul,add_zero] at fxy gxy
  have det : f 2*g 3-f 3*g 2≠0 := by
    intro zero
    have ef : f 0= -(f 2*x+f 3*y) :=by linear_combination fxy
    have eg : g 0= -(g 2*x+g 3*y) :=by linear_combination gxy
    obtain ⟨i,j,bad⟩:=ind
    apply bad
    have four (t : Fin 4) : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      (try simp only [fb,gb,ef,eg,zero_mul,mul_zero]) <;> first
      | rfl
      | linear_combination zero
      | linear_combination -zero
      | linear_combination x*zero
      | linear_combination -x*zero
      | linear_combination y*zero
      | linear_combination -y*zero
  apply singleton_bound (x:=x) (y:=y)
  intro X Y p; obtain ⟨fXY,gXY⟩:=p
  simp only [eval,fb,gb,zero_mul,add_zero] at fXY gXY
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (f 2*g 3-f 3*g 2)*(X-x)=0 by
      linear_combination g 3*(fXY-fxy)-f 3*(gXY-gxy))).resolve_left det)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (f 2*g 3-f 3*g 2)*(Y-y)=0 by
      linear_combination f 2*(gXY-gxy)-g 2*(fXY-fxy))).resolve_left det)

/-- Two independent equations have at most two common affine points, or their
entire intersection is a single vertical or horizontal line. Empty, constant
and affine equations are included in this classification. -/
theorem classify {K : Type*} [Field K] {f g : Form K} (ind : Independent f g) : Alternatives f g := by
  by_cases nonempty : ∃x y, Common f g x y
  · obtain ⟨x,y,p⟩:=nonempty
    by_cases first : f 1=0
    · by_cases second : g 1=0
      · exact Or.inl (affine_pair first second ind p)
      · have si : Independent g f := by
          obtain ⟨i,j,bad⟩:=ind
          exact ⟨j,i,by simpa only [mul_comm] using bad⟩
        have alt:=with_pivot second si (show Common g f x y from p.symm)
        simpa only [Alternatives,AtMost,LeftLine,RightLine,Common,and_comm] using alt
    · exact with_pivot first ind p
  · left; intro S inside
    have empty : S=∅:=eq_empty_iff_forall_not_mem.mpr (fun z hz=>nonempty ⟨_,_,inside z hz⟩)
    simp [empty]

/-- Points outside whole common coordinate lines always number at most two.
The condition can be applied on any finite subset, including unit pairs. -/
theorem off_lines {K : Type*} [Field K] {f g : Form K} (ind : Independent f g)
    (S : Finset (K×K)) (inside : ∀z∈S, Common f g z.1 z.2)
    (outside : ∀z∈S, (¬∀y, Common f g z.1 y) ∧ (¬∀x, Common f g x z.2)) : S.card≤2 := by
  rcases classify ind with few|⟨t,vert⟩|⟨t,hor⟩
  · exact few S inside
  · have empty : S=∅ := eq_empty_iff_forall_not_mem.mpr (by
      intro z hz
      have fixed:=(vert _ _).mp (inside _ hz)
      exact (outside _ hz).1 (fun _=>(vert _ _).mpr fixed))
    simp [empty]
  · have empty : S=∅ := eq_empty_iff_forall_not_mem.mpr (by
      intro z hz
      have fixed:=(hor _ _).mp (inside _ hz)
      exact (outside _ hz).2 (fun _=>(hor _ _).mpr fixed))
    simp [empty]

/-- When the mixed coefficient survives, a common ruling has an explicit
coordinate ratio made from two coefficients of the single row. -/
theorem ruling_ratios {K : Type*} [Field K] {f g : Form K} (mixed : f 1≠0) (t : K) :
    (LeftLine f g t → t= -(f 3)/f 1) ∧ (RightLine f g t → t= -(f 2)/f 1) := by
  constructor <;> intro line <;> apply (eq_div_iff mixed).mpr
  · have a:=((line t 0).mpr rfl).1
    have b:=((line t 1).mpr rfl).1
    unfold eval at a b; linear_combination b-a
  · have a:=((line 0 t).mpr rfl).1
    have b:=((line 1 t).mpr rfl).1
    unfold eval at a b; linear_combination b-a

end PrimeFactors.BilinearRelationIntersection
