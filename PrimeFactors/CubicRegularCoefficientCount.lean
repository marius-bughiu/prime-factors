import PrimeFactors.CubicIrreducibleFamily
import PrimeFactors.CubicRootPermutation
import Mathlib.Algebra.CubicDiscriminant

/-! Exactly p−1 monic norm-one cubics on two coefficients have repeated
roots. Their unique repeated root parametrizes them over the base field. -/
namespace PrimeFactors.CubicRegularCoefficientCount

open Polynomial Finset CubicIrreducibleFamily
open scoped Classical
open private PrimeFactors.LucasNormExactCount.descent PrimeFactors.LucasNormExactCount.frobBase
  from PrimeFactors.LucasNormExactCount

variable {p : ℕ} [Fact p.Prime]

noncomputable def regular (p : ℕ) [Fact p.Prime] :=
  univ.filter (fun r : Row p=>(roots r).card=3)

private noncomputable def bag (r : Row p) :=
  ((poly r).map (algebraMap (ZMod p) (Ext p))).roots

private def cubic (r : Row p) : Cubic (ZMod p) := ⟨1,-r.1,r.2,-1⟩

private theorem toPoly (r : Row p) : (cubic r).toPoly=poly r := by
  simp [Cubic.toPoly,cubic,poly,sub_eq_add_neg]

private theorem triple (r : Row p) :
    ∃a b c : Ext p, bag r=CubicRootPermutation.roots a b c := by
  let f:=algebraMap (ZMod p) (Ext p)
  obtain ⟨a,b,c,h⟩ := (Cubic.splits_iff_roots_eq_three (P:=cubic r) (φ:=f) (by exact one_ne_zero)).mp
    (IsAlgClosed.splits_codomain _)
  rw [Cubic.map_roots,toPoly] at h
  exact ⟨a,b,c,by simpa only [CubicRootPermutation.roots,Multiset.singleton_add,Multiset.cons_add] using h⟩

private theorem coefficients {r : Row p} {a b c : Ext p} (seen : bag r=CubicRootPermutation.roots a b c) :
    algebraMap _ _ r.1=a+b+c ∧ algebraMap _ _ r.2=a*b+a*c+b*c ∧ a*b*c=1 := by
  let f:=algebraMap (ZMod p) (Ext p)
  have h : (Cubic.map f (cubic r)).roots={a,b,c}:=by
    rw [Cubic.map_roots,toPoly]
    simpa only [CubicRootPermutation.roots,Multiset.singleton_add,Multiset.cons_add] using seen
  have ha : (cubic r).a≠0:=one_ne_zero
  have A:=Cubic.b_eq_three_roots ha h
  have B:=Cubic.c_eq_three_roots ha h
  have C:=Cubic.d_eq_three_roots ha h
  simp only [cubic,map_one,map_neg,one_mul,neg_inj] at A B C
  exact ⟨A,B,C.symm⟩

private theorem square_unique {K : Type*} [Field K] {a b c d : K}
    (h : CubicRootPermutation.roots a a b=CubicRootPermutation.roots c c d) : a=c := by
  by_contra ne
  have ct:=congrArg (Multiset.count a) h
  simp only [CubicRootPermutation.roots,Multiset.count_add,Multiset.count_singleton] at ct
  split_ifs at ct <;> simp_all

/-- Coefficients of (X−u)²(X−u⁻²). -/
noncomputable def repeated (u : (ZMod p)ˣ) : Row p :=
  let a:ZMod p:=u
  let b:=(a*a)⁻¹
  (a+a+b,a*a+a*b+a*b)

private theorem repeated_bag (u : (ZMod p)ˣ) :
    let a:Ext p:=algebraMap (ZMod p) (Ext p) u
    bag (repeated u)=CubicRootPermutation.roots a a ((a*a)⁻¹) := by
  let f:=algebraMap (ZMod p) (Ext p);let a:Ext p:=f u;let b:=(a*a)⁻¹
  have an : a≠0:=(map_ne_zero f).mpr u.ne_zero
  have norm : a*a*b=1:=mul_inv_cancel₀ (mul_ne_zero an an)
  have fact : (poly (repeated u)).map f=(X-C a)*(X-C a)*(X-C b) := by
    rw [Cubic.prod_X_sub_C_eq]
    simp only [poly,repeated,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,Polynomial.map_one,map_add,map_mul,
      map_inv₀,Cubic.toPoly,map_one,map_neg,C_add,C_mul,one_mul,a,b]
    have cn : C a*C a*C b=(1:(Ext p)[X]):=by rw [←C_mul,←C_mul,norm,map_one]
    rw [cn]
    ring
  change ((poly (repeated u)).map f).roots=_
  rw [fact]
  have inverse:=Polynomial.roots_multiset_prod_X_sub_C (CubicRootPermutation.roots a a b)
  simpa only [CubicRootPermutation.roots,Multiset.map_add,Multiset.prod_add,Multiset.map_singleton,
    Multiset.prod_singleton] using inverse

theorem repeated_injective : Function.Injective (repeated (p:=p)) := by
  intro u v eq
  have h:=(repeated_bag u).symm.trans ((congrArg bag eq).trans (repeated_bag v))
  exact Units.ext ((algebraMap (ZMod p) (Ext p)).injective (square_unique h))

private theorem not_regular_iff (r : Row p) :
    r∉regular p ↔ ∃u : (ZMod p)ˣ,repeated u=r := by
  constructor
  · intro singular
    obtain ⟨x,y,z,bagH⟩:=triple r
    have distinct : ¬(x≠y ∧ x≠z ∧ y≠z):=by
      rintro ⟨xy,xz,yz⟩;apply singular;apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change (bag r).toFinset.card=3
      rw [bagH];simp [CubicRootPermutation.roots,xy,xz,yz]
    obtain ⟨a,b,h⟩ : ∃a b : Ext p, bag r=CubicRootPermutation.roots a a b:=by
      by_cases xy : x=y
      · exact ⟨y,z,xy ▸ bagH⟩
      by_cases xz : x=z
      · subst z;exact ⟨x,y,by simpa only [CubicRootPermutation.roots,add_comm,add_assoc,add_left_comm] using bagH⟩
      have yz : y=z:=by tauto
      subst z;exact ⟨y,x,by simpa only [CubicRootPermutation.roots,add_comm,add_assoc,add_left_comm] using bagH⟩
    obtain ⟨A,B,C⟩:=coefficients h
    have c0 : a^p*a^p*b^p=1:=by rw [←mul_pow,←mul_pow,C,one_pow]
    have trace : a^p+a^p+b^p=a+a+b:=by
      rw [←add_pow_char,←add_pow_char,←A,PrimeFactors.LucasNormExactCount.frobBase]
    have pairs : a^p*a^p+a^p*b^p+a^p*b^p=a*a+a*b+a*b:=by
      rw [←mul_pow,←mul_pow,←add_pow_char,←add_pow_char,←B,PrimeFactors.LucasNormExactCount.frobBase]
    have invsum {u v w : Ext p} (one : u*v*w=1) : u⁻¹+v⁻¹+w⁻¹=u*v+u*w+v*w:=by
      rw [inv_eq_of_mul_eq_one_right (a:=u) (b:=v*w) (by linear_combination one),
        inv_eq_of_mul_eq_one_right (a:=v) (b:=u*w) (by linear_combination one),
        inv_eq_of_mul_eq_one_right (a:=w) (b:=u*v) (by linear_combination one)];ring
    have eq:=(CubicRootPermutation.coefficients_iff C c0).mp ⟨trace,(invsum c0).trans (pairs.trans (invsum C).symm)⟩
    obtain ⟨t,tv⟩:=PrimeFactors.LucasNormExactCount.descent a (square_unique eq)
    have an : a≠0:=by rintro rfl;simp at C
    have tn : t≠0:=(map_ne_zero (algebraMap (ZMod p) (Ext p))).mp (tv ▸ an)
    let u:=Units.mk0 t tn
    have other : (a*a)⁻¹=b:=inv_eq_of_mul_eq_one_right C
    refine ⟨u,Prod.ext ((algebraMap (ZMod p) (Ext p)).injective ?_) ((algebraMap (ZMod p) (Ext p)).injective ?_)⟩
    · simpa only [repeated,u,Units.val_mk0,map_add,map_mul,map_inv₀,tv,other] using A.symm
    · simpa only [repeated,u,Units.val_mk0,map_add,map_mul,map_inv₀,tv,other] using B.symm
  · rintro ⟨u,rfl⟩ h
    have c:=(mem_filter.mp h).2;change (bag (repeated u)).toFinset.card=3 at c
    rw [repeated_bag] at c
    simp only [CubicRootPermutation.roots,Multiset.toFinset_add,Multiset.toFinset_singleton,union_self] at c
    have bounds:=card_union_le ({algebraMap (ZMod p) (Ext p) (u:ZMod p)} : Finset (Ext p)) {((algebraMap (ZMod p) (Ext p) (u:ZMod p))*(algebraMap (ZMod p) (Ext p) (u:ZMod p)))⁻¹}
    simp only [card_singleton] at bounds;omega

/-- All two-coefficient rows minus one for each possible repeated unit root. -/
theorem count : (regular p).card=p^2-p+1 := by
  have comp : (regular p)ᶜ=univ.image (repeated (p:=p)):=by ext r;simp [not_regular_iff]
  have card : (regular p)ᶜ.card=p-1:=by
    rw [comp,card_image_of_injective _ repeated_injective,card_univ,ZMod.card_units]
  have all:=card_compl_add_card (regular p)
  rw [card] at all;simp only [Fintype.card_prod,ZMod.card,←sq] at all
  have pos : 0<p:=(Fact.out : p.Prime).pos
  have ple : p≤p^2:=by nlinarith
  omega

end PrimeFactors.CubicRegularCoefficientCount
