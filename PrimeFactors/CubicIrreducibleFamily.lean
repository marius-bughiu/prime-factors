import PrimeFactors.LucasNormExactCount
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-! The roots of the irreducible monic cubics with constant coefficient −1
are exactly the non-base-field norm-one points, in disjoint three-point
Frobenius orbits. All root sets below lie in the same algebraic closure. -/
namespace PrimeFactors.CubicIrreducibleFamily

open Polynomial Finset
open scoped Classical
open private descent frobBase from PrimeFactors.LucasNormExactCount
abbrev Ext (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
variable {p : ℕ} [Fact p.Prime]
abbrev Row (p : ℕ) := ZMod p × ZMod p
noncomputable def poly (r : Row p) : (ZMod p)[X] := X^3-C r.1*X^2+C r.2*X-1
noncomputable def family (p : ℕ) [Fact p.Prime] := univ.filter (fun r : Row p=>Irreducible (poly r))
noncomputable def roots (r : Row p) := ((poly r).map (algebraMap (ZMod p) (Ext p))).roots.toFinset
noncomputable def matching (p q : ℕ) [Fact p.Prime] := (family p).filter fun r=>∀x∈roots r,x^q∈roots r
def M (p : ℕ) := p^2+p+1

private theorem degree (r : Row p) : (poly r).natDegree=3 := by unfold poly;compute_degree <;> norm_num
private theorem monic (r : Row p) : (poly r).Monic := by unfold poly;monicity <;> norm_num
private theorem eval_mem (r : Row p) (x : Ext p) : x∈roots r ↔
    x^3-algebraMap _ _ r.1*x^2+algebraMap _ _ r.2*x-1=0 := by
  rw [roots,Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero (monic r).ne_zero)]
  simp [poly,IsRoot]
private theorem frob_mem {r : Row p} {x : Ext p} (h : x∈roots r) : x^p∈roots r := by
  rw [eval_mem] at h ⊢
  let F:=frobenius (Ext p) p
  have eq:=congrArg F h
  simp only [map_sub,map_pow,map_mul,map_add,map_one,map_zero] at eq
  simpa only [F,frobenius_def,frobBase] using eq

private theorem base_free {r : Row p} (h : r∈family p) {x : Ext p} (hx : x∈roots r) : x^p≠x := by
  intro fix
  obtain ⟨a,rfl⟩:=descent x fix
  have nz:=(monic r).ne_zero
  have key:=((monic r).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [degree];decide) (by rw [degree])).mp (mem_filter.mp h).2
  have atBase : (poly r).IsRoot a := by
    apply (algebraMap (ZMod p) (Ext p)).injective
    simpa [poly,IsRoot] using (eval_mem r _).mp hx
  have := (mem_roots nz).mpr atBase
  simp [key] at this

theorem three {r : Row p} (h : r∈family p) : (roots r).card=3 := by
  let f:=algebraMap (ZMod p) (Ext p)
  have sep : (poly r).Separable := PerfectField.separable_of_irreducible (mem_filter.mp h).2
  have split : ((poly r).map f).Splits (RingHom.id _) := IsAlgClosed.splits_domain _
  have card:=natDegree_eq_card_roots' split
  rw [map_id,Polynomial.natDegree_map,degree] at card
  rw [roots,Multiset.toFinset_card_of_nodup (nodup_roots ((separable_map f).mpr sep))]
  exact card.symm

private theorem cycle {T : Type*} [DecidableEq T] (S : Finset T) (F : T→T)
    (inj : Function.Injective F) (size : S.card=3) (into : ∀u∈S,F u∈S)
    (free : ∀u∈S,F u≠u) {u : T} (hu : u∈S) :
    S={u,F u,F (F u)} ∧ F (F (F u))=u ∧ u≠F u ∧ u≠F (F u) ∧ F u≠F (F u) := by
  have hv:=into _ hu
  have uv:=(free _ hu).symm
  obtain ⟨w,hw,wn⟩:=exists_mem_not_mem_of_card_lt_card (s:=({u,F u}:Finset T)) (t:=S)
    (by rw [card_pair uv,size];decide)
  have wu : w≠u:=fun eq=>wn (by simp [eq])
  have wv : w≠F u:=fun eq=>wn (by simp [eq])
  have cover : S={u,F u,w}:=by
    symm;apply eq_of_subset_of_card_le
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hu (And.intro hv hw)
    · rw [size,card_insert_of_not_mem (by simp [uv,wu.symm]),card_pair wv.symm]
  have cases' (t : T) (ht : t∈S) : t=u ∨ t=F u ∨ t=w := by simpa [cover] using ht
  have last : F (F u)=w := by
    rcases cases' _ (into _ hv) with bad|bad|eq
    · rcases cases' _ (into _ hw) with a|a|a
      · exact (wv (inj (a.trans bad.symm))).elim
      · exact (wu (inj a)).elim
      · exact (free _ hw a).elim
    · exact (free _ hv bad).elim
    · exact eq
  have back : F w=u := by
    rcases cases' _ (into _ hw) with eq|bad|bad
    · exact eq
    · exact (wu (inj bad)).elim
    · exact (free _ hw bad).elim
  exact ⟨last.symm ▸ cover,last ▸ back,uv,last.symm ▸ wu.symm,last.symm ▸ wv.symm⟩

theorem orbit {r : Row p} (h : r∈family p) {u : Ext p} (hu : u∈roots r) :
    roots r={u,u^p,(u^p)^p} ∧ ((u^p)^p)^p=u ∧ u≠u^p ∧ u≠(u^p)^p ∧ u^p≠(u^p)^p :=
  cycle (roots r) (frobenius (Ext p) p) (RingHom.injective _) (three h)
    (fun _ hx=>frob_mem hx) (fun _ hx=>base_free h hx) hu

private theorem vieta {K : Type*} [Field K] (a b u v w : K) (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (x : u^3-a*u^2+b*u-1=0) (y : v^3-a*v^2+b*v-1=0) (z : w^3-a*w^2+b*w-1=0) :
    a=u+v+w ∧ b=u*v+u*w+v*w ∧ u*v*w=1 := by
  have d (r t : K) (ne : r≠t) (hr : r^3-a*r^2+b*r-1=0) (ht : t^3-a*t^2+b*t-1=0) :
      r^2+r*t+t^2-a*(r+t)+b=0 := by
    apply (mul_eq_zero.mp (show (r-t)*(r^2+r*t+t^2-a*(r+t)+b)=0 by linear_combination hr-ht)).resolve_left (sub_ne_zero.mpr ne)
  have h:=d u v uv x y
  have j:=d u w uw x z
  have f : u+v+w-a=0 := (mul_eq_zero.mp (show (v-w)*(u+v+w-a)=0 by linear_combination h-j)).resolve_left (sub_ne_zero.mpr vw)
  have A : a=u+v+w:=by linear_combination -f
  subst a
  have B : b=u*v+u*w+v*w:=by linear_combination h
  subst b
  exact ⟨rfl,rfl,by linear_combination x⟩

theorem parameters {r : Row p} (h : r∈family p) {u : Ext p} (hu : u∈roots r) :
    algebraMap _ _ r.1=u+u^p+(u^p)^p ∧
    algebraMap _ _ r.2=u*u^p+u*(u^p)^p+u^p*(u^p)^p ∧ u^(M p)=1 := by
  obtain ⟨_,_,a,b,c⟩:=orbit h hu
  obtain ⟨A,B,C⟩:=vieta _ _ _ _ _ a b c ((eval_mem _ _).mp hu)
    ((eval_mem _ _).mp (frob_mem hu)) ((eval_mem _ _).mp (frob_mem (frob_mem hu)))
  exact ⟨A,B,by rw [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul];exact C⟩

/-- Two distinct irreducible coefficient pairs have disjoint root sets. -/
theorem disjoint {r t : Row p} (hr : r∈family p) (ht : t∈family p) (ne : r≠t) :
    Disjoint (roots r) (roots t) := by
  apply disjoint_left.mpr
  intro u ur ut
  have a:=parameters hr ur
  have b:=parameters ht ut
  exact ne (Prod.ext ((algebraMap _ (Ext p)).injective (a.1.trans b.1.symm))
    ((algebraMap _ (Ext p)).injective (a.2.1.trans b.2.1.symm)))

/-- Each non-base norm-one element produces a genuine irreducible coefficient pair. -/
theorem realization {u : Ext p} (norm : u^(M p)=1) (nonbase : u^p≠u) : ∃r∈family p,u∈roots r := by
  let F:=frobenius (Ext p) p
  let v:=F u
  let w:=F v
  have product : u*v*w=1:=by
    change u*u^p*(u^p)^p=1
    rwa [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at norm
  have un : u≠0:=by rintro rfl;simp at product
  have vn : v≠0:=by dsimp [v];exact (map_ne_zero F).mpr un
  have wn : w≠0:=by dsimp [w];exact (map_ne_zero F).mpr vn
  have back : F w=u:=by
    have turn : v*w*F w=1 := by simpa only [map_mul,map_one] using congrArg F product
    apply mul_left_cancel₀ (mul_ne_zero vn wn)
    calc v*w*F w=1:=turn
         _=v*w*u:=product.symm.trans (by ring)
  obtain ⟨a,ha⟩:=descent (u+v+w) (by
    change F (u+v+w)=_;rw [map_add,map_add,back];change v+w+u=_;ring)
  obtain ⟨b,hb⟩:=descent (u*v+u*w+v*w) (by
    change F (u*v+u*w+v*w)=_;rw [map_add,map_add,map_mul,map_mul,map_mul,back];change v*w+v*u+w*u=_;ring)
  let r : Row p:=(a,b)
  have factor (x : Ext p) : x∈roots r ↔ (x-u)*(x-v)*(x-w)=0 := by
    rw [eval_mem]
    change (x^3-algebraMap _ _ a*x^2+algebraMap _ _ b*x-1=0) ↔ _
    rw [ha,hb,←product]
    ring_nf
  have ir : Irreducible (poly r) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degree];decide)
    intro k hk
    let x:=algebraMap (ZMod p) (Ext p) k
    have xr : x∈roots r:=by
      rw [eval_mem]
      simpa only [poly,IsRoot,eval_sub,eval_add,eval_pow,eval_mul,eval_C,eval_X,eval_one,
        map_sub,map_pow,map_mul,map_add,map_zero,map_one,x] using congrArg (algebraMap (ZMod p) (Ext p)) hk
    have fixed : F x=x:=frobBase k
    have eq:=(factor x).mp xr
    simp only [mul_eq_zero,sub_eq_zero] at eq
    rcases eq with (eq|eq)|eq
    · exact nonbase (eq ▸ fixed)
    · rw [eq] at fixed
      exact nonbase (F.injective fixed)
    · rw [eq] at fixed
      exact nonbase (F.injective (F.injective fixed))
  exact ⟨r,mem_filter.mpr ⟨mem_univ _,ir⟩,(factor u).mpr (by simp)⟩

/-- Checking where one root goes suffices to check all three. -/
theorem match_iff {q : ℕ} {r : Row p} (hr : r∈family p) {u : Ext p} (hu : u∈roots r) :
    r∈matching p q ↔ u^q∈roots r := by
  constructor
  · intro h;exact (mem_filter.mp h).2 _ hu
  · intro h;apply mem_filter.mpr;refine ⟨hr,?_⟩
    intro x hx
    rw [(orbit hr hu).1] at hx
    rcases (by simpa using hx : x=u ∨ x=u^p ∨ x=(u^p)^p) with rfl|rfl|rfl
    · exact h
    · simpa only [←pow_mul,Nat.mul_comm p q] using frob_mem h
    · simpa only [←pow_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using frob_mem (frob_mem h)

/-- On an irreducible cubic, preserving the root set also permutes it.
The images of the three roots are the orbit of the first image. -/
theorem match_image_iff {q : ℕ} {r : Row p} (hr : r∈family p) :
    r∈matching p q ↔ (roots r).image (·^q)=roots r := by
  constructor
  · intro hm
    obtain ⟨u,hu⟩:=card_pos.mp (by rw [three hr];decide)
    have h:=(match_iff hr hu).mp hm
    calc
      _ = {u^q,(u^q)^p,((u^q)^p)^p} := by
        rw [(orbit hr hu).1];simp only [image_insert,image_singleton,←pow_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ = _ := (orbit hr h).1.symm
  · intro eq;apply mem_filter.mpr;refine ⟨hr,?_⟩
    intro x h
    exact eq ▸ mem_image_of_mem (·^q) h

end PrimeFactors.CubicIrreducibleFamily
