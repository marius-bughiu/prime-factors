import PrimeFactors.CubicDiscriminantFiber

/-! Ordered collisions of repeated-root trace parameters are the nonzero
affine points of the fixed curve x³+t²=1. -/
namespace PrimeFactors.CubicDiscriminantFiberCurve

open Finset CubicDiscriminantGate CubicDiscriminantFiber
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

noncomputable def pairs (p : ℕ) [Fact p.Prime] := univ.filter fun z : ZMod p×ZMod p=>
  z.1≠z.2 ∧ z.1*z.2*(z.1+z.2)=2
noncomputable def curve (p : ℕ) [Fact p.Prime] := univ.filter fun z : ZMod p×ZMod p=>
  z.1≠0 ∧ z.2≠0 ∧ z.1^3+z.2^2=1

private theorem to_curve (op : p≠2) {x y : ZMod p} (ne : x≠y) (eq : x*y*(x+y)=2) :
    (2/(x+y),(x-y)/(x+y))∈curve p := by
  have sum : x+y≠0:=by rintro h;rw [h,mul_zero] at eq;exact two_ne op eq.symm
  refine mem_filter.mpr ⟨mem_univ _,div_ne_zero (two_ne op) sum,div_ne_zero (sub_ne_zero.mpr ne) sum,?_⟩
  change (2/(x+y))^3+((x-y)/(x+y))^2=1
  field_simp
  linear_combination -4*(x+y)^2*eq

private theorem from_curve (op : p≠2) {x t : ZMod p} (nx : x≠0) (nt : t≠0) (eq : x^3+t^2=1) :
    ((1+t)/x,(1-t)/x)∈pairs p := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro h
    change (1+t)/x=(1-t)/x at h
    field_simp at h
    exact mul_ne_zero (two_ne op) nt (by linear_combination h)
  · change (1+t)/x*((1-t)/x)*((1+t)/x+(1-t)/x)=2
    field_simp
    linear_combination -2*eq

theorem curve_count (op : p≠2) : (pairs p).card=(curve p).card := by
  refine card_bij' (fun z _=>(2/(z.1+z.2),(z.1-z.2)/(z.1+z.2)))
    (fun z _=>((1+z.2)/z.1,(1-z.2)/z.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ m;obtain ⟨ne,eq⟩:=(mem_filter.mp m).2
    exact to_curve op ne eq
  · rintro ⟨x,y⟩ m;obtain ⟨nx,ny,eq⟩:=(mem_filter.mp m).2
    exact from_curve op nx ny eq
  · rintro ⟨x,y⟩ m;obtain ⟨_,eq⟩:=(mem_filter.mp m).2
    have sum : x+y≠0:=by intro h;change x*y*(x+y)=2 at eq;rw [h,mul_zero] at eq;exact two_ne op eq.symm
    apply Prod.ext <;> dsimp only <;> field_simp [sum,two_ne op] <;> ring
  · rintro ⟨x,y⟩ m;obtain ⟨nx,_,_⟩:=(mem_filter.mp m).2
    change x≠0 at nx
    have sum : (1+y)/x+(1-y)/x=2/x:=by ring
    apply Prod.ext
    · dsimp only;rw [sum];field_simp [nx,two_ne op]
    · dsimp only;rw [sum];field_simp [nx,two_ne op];ring

/-- All nonzero ordinates other than ±1 occur exactly once if cubing permutes the field. -/
theorem curve_permutation (op : p≠2) (cop : (p-1).Coprime 3) : (curve p).card=p-3 := by
  have base : (Nat.card (ZMod p)ˣ).Coprime 3:=by rwa [Nat.card_eq_fintype_card,ZMod.card_units]
  have cubing:=base.pow_left_bijective (G:=(ZMod p)ˣ)
  let A:=(univ:Finset (ZMod p))\{0,1,-1}
  have values : (curve p).image Prod.snd=A:=by
    ext t
    simp only [A,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,mem_image]
    constructor
    · rintro ⟨⟨x,t⟩,m,rfl⟩;obtain ⟨nx,nt,eq⟩:=(mem_filter.mp m).2
      change x≠0 at nx;change t≠0 at nt;change x^3+t^2=1 at eq
      rintro (rfl|rfl|rfl)
      · exact nt rfl
      · simp [nx] at eq
      · simp [nx] at eq
    · intro out
      have nz : 1-t^2≠0:=by
        intro h
        have prod : (t-1)*(t+1)=0:=by linear_combination -h
        rcases mul_eq_zero.mp prod with one|neg
        · exact out (Or.inr (Or.inl (sub_eq_zero.mp one)))
        · exact out (Or.inr (Or.inr (by linear_combination neg)))
      obtain ⟨u,hu⟩:=cubing.surjective (Units.mk0 (1-t^2) nz)
      have val : (u:ZMod p)^3=1-t^2:=congrArg (fun z : (ZMod p)ˣ=>z.val) hu
      exact ⟨(u,t),mem_filter.mpr ⟨mem_univ _,u.ne_zero,fun h=>out (Or.inl h),by linear_combination val⟩,rfl⟩
  have inj : Set.InjOn Prod.snd (↑(curve p) : Set (ZMod p×ZMod p)):=by
    rintro ⟨x,t⟩ hx ⟨y,s⟩ hy eq
    change t=s at eq;subst s
    obtain ⟨nx,_,ex⟩:=(mem_filter.mp hx).2;obtain ⟨ny,_,ey⟩:=(mem_filter.mp hy).2
    change x^3+t^2=1 at ex;change y^3+t^2=1 at ey
    refine Prod.ext ?_ rfl
    have e : (Units.mk0 x nx)^3=(Units.mk0 y ny)^3:=Units.ext (by change x^3=y^3;linear_combination ex-ey)
    exact congrArg Units.val (cubing.injective e)
  have size:=card_image_of_injOn inj
  rw [values] at size
  have diff : (1:ZMod p)≠ -1:=by intro eq;exact two_ne op (by linear_combination eq)
  have count : A.card=p-3:=by
    dsimp only [A]
    rw [card_sdiff (subset_univ _),card_univ,ZMod.card]
    simp [diff]
  exact size.symm.trans count

end PrimeFactors.CubicDiscriminantFiberCurve
