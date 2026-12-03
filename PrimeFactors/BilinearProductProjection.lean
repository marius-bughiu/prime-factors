import PrimeFactors.BilinearRelationMenu

/-! Project a pair of supplied bilinear equations onto the product coordinate.
The reciprocal equation gives a degree-four constraint on a raw field ending. -/
namespace PrimeFactors.BilinearProductProjection

open BilinearRelationIntersection BilinearRelationMenu Finset
open Polynomial hiding eval
open scoped Classical

/-- The two numerators in Cramer's rule are affine in the chosen product. -/
structure Chart (A : Type*) where
  m : A
  x₀ : A
  x₁ : A
  y₀ : A
  y₁ : A

structure Coeffs (A : Type*) where
  c : A
  b : A
  a : A

variable {A : Type*} [CommRing A]

noncomputable def chart (f g : Form A) : Chart A where
  m := f 2*g 3-g 2*f 3
  x₀ := g 0*f 3-f 0*g 3
  x₁ := g 1*f 3-f 1*g 3
  y₀ := f 0*g 2-g 0*f 2
  y₁ := f 1*g 2-g 1*f 2

noncomputable def quad (h : Chart A) : Coeffs A :=
  ⟨h.x₀*h.y₀,h.x₀*h.y₁+h.x₁*h.y₀-h.m^2,h.x₁*h.y₁⟩

noncomputable def value (c : Coeffs A) (z : A) := c.c+c.b*z+c.a*z^2

def Nonzero (c : Coeffs A) := c.c≠0 ∨ c.b≠0 ∨ c.a≠0

noncomputable def raw (c : Coeffs A) (n a : A) := c.c*a^4+c.b*n*a^2+c.a*n^2

theorem cramer {f g : Form A} {x y : A} (sol : Common f g x y) :
    let h:=chart f g
    h.m*x=h.x₀+h.x₁*(x*y) ∧ h.m*y=h.y₀+h.y₁*(x*y) := by
  obtain ⟨F,G⟩:=sol; dsimp only [eval] at F G; dsimp only [chart]
  constructor
  · linear_combination g 3*F-f 3*G
  · linear_combination f 2*G-g 2*F

private theorem expansion (h : Chart A) (t : A) :
    value (quad h) t=(h.x₀+h.x₁*t)*(h.y₀+h.y₁*t)-h.m^2*t := by
  dsimp [value,quad];ring

theorem raw_identity (c : Coeffs A) {x y a n : A} (prod : a^2*(x*y)=n) :
    raw c n a=a^4*value c (x*y) := by rw [←prod];dsimp [raw,value];ring

variable {K : Type*} [Field K]

/-- For nonzero determinant, each admissible product has exactly one ordered
point. The quadratic condition is both necessary and sufficient. -/
theorem fiber {f g : Form K} (hm : (chart f g).m≠0) (t x y : K) :
    Common f g x y ∧ x*y=t ↔
    value (quad (chart f g)) t=0 ∧
      x=((chart f g).x₀+(chart f g).x₁*t)/(chart f g).m ∧
      y=((chart f g).y₀+(chart f g).y₁*t)/(chart f g).m := by
  constructor
  · rintro ⟨sol,rfl⟩;obtain ⟨u,v⟩:=cramer sol
    refine ⟨?_,(eq_div_iff hm).mpr (by rw [mul_comm];exact u),
      (eq_div_iff hm).mpr (by rw [mul_comm];exact v)⟩
    rw [expansion,←u,←v];ring
  · rintro ⟨root,xs,ys⟩
    have u:=(eq_div_iff hm).mp xs; have v:=(eq_div_iff hm).mp ys
    rw [expansion,←u,←v] at root
    have prod : x*y=t := sub_eq_zero.mp ((mul_eq_zero.mp (show (chart f g).m^2*(x*y-t)=0 by
      linear_combination root)).resolve_left (pow_ne_zero _ hm))
    refine ⟨⟨?_,?_⟩,prod⟩ <;> apply (mul_eq_zero.mp (show (chart f g).m*_=0 from ?_)).resolve_left hm <;>
      dsimp [eval,chart] at u v ⊢ <;> rw [←prod] at u v
    · linear_combination f 2*u+f 3*v
    · linear_combination g 2*u+g 3*v

private theorem nz_quad {f g : Form K} {x y : K} (sol : Witness f g (x,y))
    (hm : (chart f g).m≠0) : Nonzero (quad (chart f g)) := by
  let h:=chart f g
  change Nonzero (quad h)
  change h.m≠0 at hm
  by_contra no
  simp only [Nonzero,not_or,not_not,quad] at no
  have allroot (t : K) : value (quad h) t=0 := by simp [value,quad,no.1,no.2.1,no.2.2]
  have allfit (t : K) : Common f g ((h.x₀+h.x₁*t)/h.m) ((h.y₀+h.y₁*t)/h.m) :=
    ((fiber hm t _ _).mpr ⟨allroot _,rfl,rfl⟩).1
  obtain ⟨hx,hy⟩:=cramer sol.2.1
  change h.m*x=h.x₀+h.x₁*(x*y) at hx
  change h.m*y=h.y₀+h.y₁*(x*y) at hy
  have one : h.x₁≠0 ∨ h.y₁≠0 := by
    by_contra! both
    have t:=no.2.1; simp [both] at t; exact hm t
  rcases mul_eq_zero.mp no.2.2 with X|Y
  · have nz:=one.resolve_left (not_not.mpr X)
    apply sol.2.2.1; intro b
    let t:=(h.m*b-h.y₀)/h.y₁
    have tt:=(div_mul_cancel₀ (h.m*b-h.y₀) nz)
    have a1 : (h.x₀+h.x₁*t)/h.m=x := by
      apply (div_eq_iff hm).mpr; rw [X,zero_mul,add_zero] at hx ⊢; linear_combination -hx
    have a2 : (h.y₀+h.y₁*t)/h.m=b := by apply (div_eq_iff hm).mpr;dsimp [t];linear_combination tt
    simpa only [a1,a2] using allfit t
  · have nz:=one.resolve_right (not_not.mpr Y)
    apply sol.2.2.2; intro a
    let t:=(h.m*a-h.x₀)/h.x₁
    have tt:=(div_mul_cancel₀ (h.m*a-h.x₀) nz)
    have a1 : (h.x₀+h.x₁*t)/h.m=a := by apply (div_eq_iff hm).mpr;dsimp [t];linear_combination tt
    have a2 : (h.y₀+h.y₁*t)/h.m=y := by
      apply (div_eq_iff hm).mpr; rw [Y,zero_mul,add_zero] at hy ⊢; linear_combination -hy
    simpa only [a1,a2] using allfit t

/-- Three explicit expressions, selected entirely from the two public rows. -/
abbrev Mode := Ordering
@[match_pattern] abbrev Mode.product : Mode := .eq
@[match_pattern] abbrev Mode.xLinear : Mode := .lt
@[match_pattern] abbrev Mode.yLinear : Mode := .gt

noncomputable def coefficients (mode : Mode) (h : Chart A) : Coeffs A :=
  match mode with
  | .product => quad h
  | .xLinear => ⟨h.x₀,h.x₁,0⟩
  | .yLinear => ⟨h.y₀,h.y₁,0⟩

noncomputable def select (h : Chart K) : Mode :=
  if h.m≠0 then .product else if h.x₀≠0 ∨ h.x₁≠0 then .xLinear else .yLinear

private theorem independent_detect {f g : Form K} {x y : K} (sol : Common f g x y)
    (ind : Independent f g) : let h:=chart f g
    h.m≠0 ∨ h.x₀≠0 ∨ h.x₁≠0 ∨ h.y₀≠0 ∨ h.y₁≠0 := by
  dsimp only [chart]; by_contra! zero
  obtain ⟨m,X,U,Y,V⟩:=zero
  have T:=affine_constraint sol; dsimp only [leading] at T
  have minor : f 0*g 1-g 0*f 1=0:=by linear_combination T+x*V-y*U
  obtain ⟨i,j,bad⟩:=ind
  apply bad
  have four (t : Fin 4) : t=0 ∨ t=1 ∨ t=2 ∨ t=3:=by omega
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;> first
    | rfl
    | linear_combination minor | linear_combination -minor
    | linear_combination m | linear_combination -m | linear_combination X | linear_combination -X
    | linear_combination U | linear_combination -U | linear_combination Y | linear_combination -Y
    | linear_combination V | linear_combination -V

/-- At every isolated point, the selected constraint is nonzero even when
Cramer's determinant vanishes. The mode depends only on the two forms. -/
theorem selected {f g : Form K} {x y : K} (sol : Witness f g (x,y)) :
    let h:=chart f g
    Nonzero (coefficients (select h) h) ∧ value (coefficients (select h) h) (x*y)=0 := by
  let h:=chart f g; change Nonzero (coefficients (select h) h) ∧ value (coefficients (select h) h) (x*y)=0
  obtain ⟨cx,cy⟩:=cramer sol.2.1
  change h.m*x=h.x₀+h.x₁*(x*y) at cx
  change h.m*y=h.y₀+h.y₁*(x*y) at cy
  by_cases hm : h.m≠0
  · simp only [select,if_pos hm,coefficients]
    exact ⟨nz_quad sol hm,((fiber hm _ _ _).mp ⟨sol.2.1,rfl⟩).1⟩
  · have z:=not_not.mp hm
    by_cases nonzero : h.x₀≠0 ∨ h.x₁≠0
    · simp only [select,if_neg hm,if_pos nonzero,coefficients,Nonzero,value,ne_self_iff_false,or_false,
        zero_mul,add_zero]
      exact ⟨nonzero,by simpa only [z,zero_mul] using cx.symm⟩
    · have choice:=independent_detect sol.2.1 sol.1
      change h.m≠0 ∨ h.x₀≠0 ∨ h.x₁≠0 ∨ h.y₀≠0 ∨ h.y₁≠0 at choice
      have last : h.y₀≠0 ∨ h.y₁≠0:=by tauto
      simp only [select,if_neg hm,if_neg nonzero,coefficients,Nonzero,value,ne_self_iff_false,or_false,
        zero_mul,add_zero]
      exact ⟨last,by simpa only [z,zero_mul] using cy.symm⟩

noncomputable def quartic (c : Coeffs K) (n : K) : K[X] :=
  C c.c*X^4+C (c.b*n)*X^2+C (c.a*n^2)

/-- The nonzero polynomial has at most four field roots for a fixed unit
product. This counts distinct raw endings, including any extraneous zero. -/
theorem raw_count (c : Coeffs K) (nz : Nonzero c) {n : K} (hn : n≠0) (S : Finset K)
    (inside : ∀a∈S,raw c n a=0) : S.card≤4 := by
  have deg : (quartic c n).natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
    simp only [quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    simp [show i≠4 by omega,show i≠2 by omega,show i≠0 by omega,show (4:ℕ)≠i by omega,
      show (2:ℕ)≠i by omega]
  have neq : quartic c n≠0 := by
    intro zero;rcases nz with h|h|h
    · have eq:=congrArg (fun q : K[X]=>q.coeff 4) zero
      simp only [quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_zero] at eq
      norm_num [h] at eq
    · have eq:=congrArg (fun q : K[X]=>q.coeff 2) zero
      simp only [quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_zero] at eq
      norm_num [h,hn] at eq
    · have eq:=congrArg (fun q : K[X]=>q.coeff 0) zero
      simp only [quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_zero] at eq
      norm_num [h,hn] at eq
  have cov : S⊆(quartic c n).roots.toFinset:=by
    intro a ha;apply Multiset.mem_toFinset.mpr;apply (mem_roots neq).mpr
    simpa [quartic,IsRoot,raw] using inside a ha
  exact (card_le_card cov).trans <| (Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg)

/-- The two public rows and product specify an even quartic directly. -/
theorem raw_selected {f g : Form K} {x y a n : K} (w : Witness f g (x,y)) (prod : a^2*(x*y)=n) :
    let h:=chart f g
    let c:=coefficients (select h) h
    Nonzero c ∧ raw c n a=0 := by
  obtain ⟨nz,root⟩:=selected w
  exact ⟨nz,by rw [raw_identity _ prod,root,mul_zero]⟩

/-- The normalized variable u=a²/n has one of the public, unscaled
reciprocal polynomials. Passing to u introduces no new roots. -/
theorem reciprocal {c : Coeffs K} {a n : K} (hn : n≠0) :
    raw c n a=0 ↔ let u:=a^2/n; c.c*u^2+c.b*u+c.a=0 := by
  have eq : n^2*(c.c*(a^2/n)^2+c.b*(a^2/n)+c.a)=raw c n a:=by unfold raw;field_simp;ring
  rw [←eq];exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hn))

/-- For either linear mode the removable zero is discarded. Nonzero raw
endings occur in at most one pair related by a change of sign. -/
theorem linear_count (c : Coeffs K) (nz : Nonzero c) (lin : c.a=0) {n : K} (nn : n≠0)
    (S : Finset K) (inside : ∀a∈S,a≠0 ∧ raw c n a=0) : S.card≤2 := by
  by_cases ne : S.Nonempty
  · obtain ⟨s,hs⟩:=ne
    have cut (w : K) (hw : w∈S) : c.c*w^2+c.b*n=0 := by
      obtain ⟨wn,h⟩:=inside w hw
      dsimp only [raw] at h;rw [lin,zero_mul,add_zero] at h
      exact (mul_eq_zero.mp (show w^2*(c.c*w^2+c.b*n)=0 by linear_combination h)).resolve_left (pow_ne_zero _ wn)
    have cc : c.c≠0:=by
      intro z;have eq:=cut s hs;rw [z,zero_mul,zero_add] at eq
      have zero:=(mul_eq_zero.mp eq).resolve_right nn
      simp only [Nonzero,z,zero,lin,ne_self_iff_false,or_self] at nz
    apply le_trans (card_le_card (t:={s,-s}) ?_)
    · exact card_le_two
    · intro w hw;have eq:=sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp ((mul_eq_zero.mp
          (show c.c*(w^2-s^2)=0 by linear_combination cut w hw-cut s hs)).resolve_left cc))
      simpa only [mem_insert,mem_singleton] using eq
  · simp [not_nonempty_iff_eq_empty.mp ne]

/-- A raw ending in an isolated normalized menu has one of the explicit
nonzero polynomials, with witnesses from that very menu. -/
theorem exceptional {M : Finset (Form K)} {x y a n : K} (ex : Exceptional M (x,y))
    (prod : a^2*(x*y)=n) : ∃ f∈M,∃g∈M,
      let h:=chart f g
      let c:=coefficients (select h) h
      Nonzero c ∧ raw c n a=0 := by
  obtain ⟨f,hf,g,hg,w⟩:=select_pair ex
  exact ⟨f,hf,g,hg,raw_selected w prod⟩

end PrimeFactors.BilinearProductProjection
