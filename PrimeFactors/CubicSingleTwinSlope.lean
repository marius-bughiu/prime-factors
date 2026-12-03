import PrimeFactors.CubicSingleTwinTrace
import PrimeFactors.CubicIrreducibleFamilyCount

/-! A line through the singular point of the cyclic trace cubic gives a
parameter t. On a Frobenius orbit it satisfies t^p(1−t)=1. This gives
at most p+1 matching roots, or (p+1)/3 genuine irreducible cubics. -/
namespace PrimeFactors.CubicSingleTwinSlope

open Polynomial Finset CubicIrreducibleFamily CubicSingleTwinTrace
open scoped Classical
open private local_read from PrimeFactors.CubicSingleTwinTrace
open private counted from PrimeFactors.CubicIrreducibleFamilyCount

variable {K : Type*} [Field K]
private def form (x y z : K) := x^3+y^3+z^3-x^2*z-x*y^2-y*z^2
private def n (t : K) := t^2-t+1
private def Z (t : K) := t^3-t^2+1
private def Xc (t : K) := Z t-2*n t
private def Yc (t : K) := Z t-2*t*n t
private def slope (x y : K) := (y-1)/(x-1)

private theorem homogeneous {x y : K} (xn : x≠0) (yn : y≠0) :
    (x/y)^2*y+y^2*x⁻¹+(x⁻¹)^2*(x/y)=x/y+y+x⁻¹ ↔ form x y 1=0 := by
  have id : x*y*((x/y)^2*y+y^2*x⁻¹+(x⁻¹)^2*(x/y)-(x/y+y+x⁻¹))=form x y 1:=by
    unfold form;field_simp [xn,yn];ring
  rw [←id,mul_eq_zero_iff_left (mul_ne_zero xn yn),sub_eq_zero]

/-- After removing the double point, the residual intersection with a
line is linear. The denominator cannot vanish at an actual point away
from the double point. -/
private theorem coordinates (two : (2:K)≠0) {x y : K} (xn : x≠1) (curve : form x y 1=0) :
    let t:=slope x y
    Z t≠0 ∧ x=Xc t/Z t ∧ y=Yc t/Z t := by
  let t:=slope x y
  let s:=x-1
  have sn : s≠0:=sub_ne_zero.mpr xn
  have sy : t*s=y-1:=div_mul_cancel₀ _ sn
  have xx : x=1+s:=by dsimp [s];ring
  have yy : y=1+t*s:=by linear_combination -sy
  have fac : form x y 1=s^2*(2*n t+s*Z t):=by rw [xx,yy];unfold form n Z;ring
  have cut:=(mul_eq_zero.mp (fac.symm.trans curve)).resolve_left (pow_ne_zero _ sn)
  have zn : Z t≠0:=by
    intro e
    rw [e,mul_zero,add_zero] at cut
    have zero:=(mul_eq_zero.mp cut).resolve_left two
    have id : Z t=t*n t-t+1:=by unfold Z n;ring
    rw [zero,mul_zero,zero_sub,e] at id
    have eq : t=1:=by linear_combination id
    rw [eq] at zero;simp [n] at zero
  change Z t≠0 ∧ x=Xc t/Z t ∧ y=Yc t/Z t
  refine ⟨zn,(eq_div_iff zn).mpr ?_,(eq_div_iff zn).mpr ?_⟩
  · unfold Xc;linear_combination cut+(Z t)*xx
  · unfold Yc;linear_combination t*cut+(Z t)*yy

variable {p : ℕ} [Fact p.Prime]

noncomputable def forwardRows (p : ℕ) [Fact p.Prime] :=
  (family p).filter fun r=>read r (p*(p+2))=r.1

private noncomputable def source (p : ℕ) [Fact p.Prime] := (forwardRows p).biUnion roots
private noncomputable def param (u : Ext p) := slope (u*u^p) (u^p)

private theorem forward_iff {r : Row p} (hr : r∈family p) {u : Ext p} (hu : u∈roots r) :
    r∈forwardRows p ↔ u^2*u^p+(u^p)^2*((u^p)^p)+((u^p)^p)^2*u=u+u^p+(u^p)^p := by
  rw [forwardRows,mem_filter,and_iff_right hr,local_read]
  rw [←(algebraMap (ZMod p) (Ext p)).injective.eq_iff,(read_roots hr hu).1,(parameters hr hu).1]

private theorem two_ne (po : 2<p) : (2:Ext p)≠0:=by
  intro e;exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po)
    ((CharP.cast_eq_zero_iff (Ext p) p 2).mp e)

private theorem encoded (po : 2<p) {u : Ext p} (mem : u∈source p) :
    (param u)^p*(1-param u)=1 ∧ u=Xc (param u)/Yc (param u) := by
  obtain ⟨r,rr,ur⟩:=mem_biUnion.mp mem
  have hr:=(mem_filter.mp rr).1
  obtain ⟨_,back,uv,_,_⟩:=orbit hr ur
  let v:=u^p
  let w:=v^p
  have norm:= (parameters hr ur).2.2
  have one : u*v*w=1:=by
    change u*u^p*(u^p)^p=1
    rwa [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at norm
  have vn : v≠0:=by intro e;rw [e] at one;simp at one
  have xn : u*v≠0:=by intro e;rw [e] at one;simp at one
  have x1 : u*v≠1:=by
    intro e;rw [e,one_mul] at one
    have u1 : u=1:=by change w^p=u at back;rw [←back,one,one_pow]
    exact uv (by rw [u1,one_pow])
  have yw : u=(u*v)/v:=(mul_div_cancel_right₀ _ vn).symm
  have ww : w=(u*v)⁻¹:= (inv_eq_of_mul_eq_one_right one).symm
  have trace:=(forward_iff hr ur).mp rr
  change u^2*v+v^2*w+w^2*u=u+v+w at trace
  have eq:= (homogeneous xn vn).mp (by rwa [←yw,←ww])
  obtain ⟨zn,a,b⟩:=coordinates (two_ne po) x1 eq
  have decode : u=Xc (param u)/Yc (param u):=by
    calc u=(u*v)/v:=yw
         _=(Xc (param u)/Z (param u))/(Yc (param u)/Z (param u)):=congrArg₂ HDiv.hDiv a b
         _=_:=div_div_div_cancel_right₀ zn _ _
  refine ⟨?_,decode⟩
  let F:=frobenius (Ext p) p
  have l : v*w≠1 := by
    intro e
    have uu : u=1:=by linear_combination one-u*e
    exact uv (by rw [uu,one_pow])
  have f : (param u)^p=slope (v*w) w := by
    change F (slope (u*v) v)=_
    simp only [slope,map_div₀,map_sub,map_one,map_mul];rfl
  rw [f];change slope (v*w) w*(1-slope (u*v) v)=1
  unfold slope;field_simp [sub_ne_zero.mpr x1,sub_ne_zero.mpr l]
  linear_combination (1-v)*one

private noncomputable def twistPoly (p : ℕ) [Fact p.Prime] : (Ext p)[X] := X^(p+1)-X^p+1
private noncomputable def targets (p : ℕ) [Fact p.Prime] := (twistPoly p).roots.toFinset

private theorem target_degree : (twistPoly p).natDegree=p+1:=by
  unfold twistPoly
  compute_degree <;> first | omega | norm_num

private theorem target_iff (t : Ext p) : t∈targets p ↔ t^p*(1-t)=1 := by
  have nz : twistPoly p≠0:=fun eq=>by have h:=target_degree (p:=p);rw [eq,natDegree_zero] at h;omega
  rw [targets,Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
  simp only [twistPoly,eval_add,eval_sub,eval_pow,eval_X,eval_one,pow_succ,eval_mul]
  constructor <;> intro h <;> linear_combination -h

/-- Includes the public product-index forward reading. There are three
underlying roots per coefficient pair, each with a distinct slope. -/
theorem sharp_upper (po : 2<p) : 3*(forwardRows p).card≤p+1 := by
  have sub : forwardRows p⊆family p:=filter_subset _ _
  rw [←counted (S:=forwardRows p) sub]
  have inj : (source p).card≤(targets p).card:=by
    apply card_le_card_of_injOn param
    · intro u hm;exact (target_iff _).mpr (encoded po hm).1
    · intro u hu v hv e;rw [(encoded po hu).2,(encoded po hv).2,e]
  exact inj.trans (((twistPoly p).roots.toFinset_card_le.trans (card_roots' _)).trans_eq target_degree)

end PrimeFactors.CubicSingleTwinSlope
