import PrimeFactors.BilinearProductProjection
import PrimeFactors.OddBilinearCoefficientHeight

/-! Integral half-minors and coefficient sizes for the product projection. -/
namespace PrimeFactors.ShortOddProductProjection

open BilinearRelationIntersection BilinearRelationMenu BilinearProductProjection ShortOddBilinearRelations
open scoped Classical
open private PrimeFactors.ShortOddBilinearRelations.minor_bound from PrimeFactors.ShortOddBilinearRelations

private def mapChart {A B} (f : A → B) (h : Chart A) : Chart B :=
  ⟨f h.m,f h.x₀,f h.x₁,f h.y₀,f h.y₁⟩

noncomputable def halfChart (f g : Form ℤ) := mapChart (fun a : ℤ=>a/2) (chart f g)

/-- Work kept over the integers up to the final field reduction. -/
noncomputable def integral (mode : Mode) (f g : Form ℤ) := coefficients mode (halfChart f g)

noncomputable def castCoeffs {K : Type*} [Ring K] (c : Coeffs ℤ) : Coeffs K :=
  ⟨(c.c:K),(c.b:K),(c.a:K)⟩

private theorem half {a : ℤ} (e : Even a) : 2*(a/2)=a := by obtain ⟨k,h⟩:=e;omega

private theorem twice {f g : Form ℤ} (fo : OddEntries f) (go : OddEntries g) :
    mapChart (fun a : ℤ=>2*a) (halfChart f g)=chart f g := by
  have sub (a b c d : ℤ) (A : Odd a) (B : Odd b) (C : Odd c) (D : Odd d) :
      2*((a*b-c*d)/2)=a*b-c*d :=half ((A.mul B).sub_odd (C.mul D))
  dsimp only [halfChart,mapChart,chart];congr 1 <;> apply sub <;> first | apply fo | apply go

private noncomputable def weight {K : Type*} [CommRing K] (mode : Mode) (t : K) :=
  if mode=Mode.product then t^2 else t

private noncomputable def scale {K : Type*} [CommRing K] (t : K) (c : Coeffs K) : Coeffs K :=
  ⟨t*c.c,t*c.b,t*c.a⟩

private theorem coeff_scale {K : Type*} [CommRing K] (mode : Mode) (t : K) (h : Chart K) :
    coefficients mode (mapChart (t*·) h)=scale (weight mode t) (coefficients mode h) := by
  cases mode <;> simp only [mapChart,weight,scale,coefficients,quad,Mode.product,ite_true,reduceCtorEq,ite_false] <;> congr 1 <;> ring

private theorem value_scale {K : Type*} [CommRing K] (t : K) (c : Coeffs K) (z : K) :
    value (scale t c) z=t*value c z := by dsimp [value,scale];ring

private theorem nz_unscale {K : Type*} [Field K] (t : K) (c : Coeffs K)
    (nz : Nonzero (scale t c)) : Nonzero c := by
  simp only [Nonzero,scale,mul_ne_zero_iff] at nz ⊢;tauto

private theorem reduction {p : ℕ} (mode : Mode) (f g : Form ℤ) (fo : OddEntries f) (go : OddEntries g) :
    coefficients mode (chart (reduce p f) (reduce p g))=
      scale (weight mode (2:ZMod p)) (castCoeffs (integral mode f g)) := by
  have cast : chart (reduce p f) (reduce p g)=mapChart (Int.cast : ℤ→ZMod p) (chart f g) := by
    dsimp [chart,reduce,mapChart];push_cast;rfl
  have mulCast (h : Chart ℤ) : mapChart (Int.cast : ℤ→ZMod p) (mapChart (fun a : ℤ=>2*a) h)=
      mapChart ((2:ZMod p)*·) (mapChart (Int.cast : ℤ→ZMod p) h) := by dsimp [mapChart];push_cast;rfl
  rw [cast,←twice fo go,mulCast,coeff_scale]
  congr 1
  cases mode <;> dsimp [coefficients,quad,integral,castCoeffs,mapChart] <;> push_cast <;> rfl

/-- The selected, bounded integer coefficients survive reduction and apply
directly to the raw first ending. -/
theorem raw_constraint {p : ℕ} [Fact p.Prime] {f g : Form ℤ} (fo : OddEntries f) (go : OddEntries g)
    (two : (2:ZMod p)≠0) {x y a n : ZMod p} (w : Witness (reduce p f) (reduce p g) (x,y))
    (prod : a^2*(x*y)=n) :
    let mode:=select (chart (reduce p f) (reduce p g))
    let c:=castCoeffs (K:=ZMod p) (integral mode f g)
    Nonzero c ∧ raw c n a=0 := by
  let mode:=select (chart (reduce p f) (reduce p g))
  let c:=castCoeffs (K:=ZMod p) (integral mode f g)
  change Nonzero c ∧ raw c n a=0
  have ⟨N,V⟩:=selected w
  change Nonzero (coefficients mode _) at N
  change value (coefficients mode _) (x*y)=0 at V
  rw [reduction mode f g fo go] at N V
  have unit : weight mode (2:ZMod p)≠0:=by cases mode <;> simp [weight,two]
  have van : value c (x*y)=0:=(mul_eq_zero.mp ((value_scale ..).symm.trans V)).resolve_left unit
  exact ⟨nz_unscale _ c N,by rw [raw_identity _ prod,van,mul_zero]⟩

private theorem limits {R : ℕ} {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (fo : OddEntries f) (go : OddEntries g) : let h:=halfChart f g;let t:=(R:ℤ)^2
    |h.m|≤t ∧ |h.x₀|≤t ∧ |h.x₁|≤t ∧ |h.y₀|≤t ∧ |h.y₁|≤t := by
  have one (u : ℤ) (size : |u|≤2*(R:ℤ)^2) (odd : Even u) : |u/2|≤(R:ℤ)^2 := by
    have H:=half odd;obtain ⟨lo,hi⟩:=abs_le.mp size;rw [abs_le];omega
  have sub (a b c d : ℤ) (A : Odd a) (B : Odd b) (C : Odd c) (D : Odd d) : Even (a*b-c*d):=
    (A.mul B).sub_odd (C.mul D)
  dsimp only [halfChart,mapChart,chart]
  refine ⟨one _ ?_ ?_,one _ ?_ ?_,one _ ?_ ?_,one _ ?_ ?_,one _ ?_ ?_⟩ <;> first
    | apply PrimeFactors.ShortOddBilinearRelations.minor_bound fs gs
    | apply PrimeFactors.ShortOddBilinearRelations.minor_bound gs fs
    | apply sub <;> first | apply fo | apply go

/-- At odd height R the quadratic mode's extremes have size at most R⁴
and its middle at most 3R⁴. The linear modes use half-minors of size R². -/
theorem heights {R : ℕ} {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (fo : OddEntries f) (go : OddEntries g) (mode : Mode) : let c:=integral mode f g
    match mode with
    | .product => |c.c|≤(R:ℤ)^4 ∧ |c.b|≤3*(R:ℤ)^4 ∧ |c.a|≤(R:ℤ)^4
    | _ => |c.c|≤(R:ℤ)^2 ∧ |c.b|≤(R:ℤ)^2 ∧ c.a=0 := by
  obtain ⟨M,X,U,Y,V⟩:=limits fs gs fo go
  have mul {a b : ℤ} (A : |a|≤(R:ℤ)^2) (B : |b|≤(R:ℤ)^2) : |a*b|≤(R:ℤ)^4 := by
    rw [abs_mul,show (R:ℤ)^4=(R:ℤ)^2*(R:ℤ)^2 by ring]
    exact mul_le_mul A B (abs_nonneg _) (sq_nonneg _)
  cases mode with
  | eq =>
    refine ⟨mul X Y,?_,mul U V⟩
    dsimp only [integral,coefficients,quad]
    rw [pow_two (halfChart f g).m]
    have tri:=abs_add_le ((halfChart f g).x₀*(halfChart f g).y₁) ((halfChart f g).x₁*(halfChart f g).y₀)
    exact (abs_sub ..).trans (by linarith only [tri,mul X V,mul U Y,mul M M])
  | lt => exact ⟨X,U,rfl⟩
  | gt => exact ⟨Y,V,rfl⟩

end PrimeFactors.ShortOddProductProjection
