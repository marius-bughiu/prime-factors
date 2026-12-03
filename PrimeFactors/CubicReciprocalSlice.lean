import PrimeFactors.CubicPartnerReadings
import PrimeFactors.LucasNormAllIndices
import Mathlib.RingTheory.Polynomial.Dickson

/-! The diagonal cubic has one fixed root. Its forward and inverse moments
are the same Dickson polynomial, translated by one. Away from the two
repeated-root coefficients its fixed points are exactly two disjoint
Lucas-norm tests after the change of parameter Q = 1/(r+1). -/
namespace PrimeFactors.CubicReciprocalSlice

open Polynomial Finset CubicPartnerReadings LucasNormPolynomial
open scoped Classical
open private local_data repeated from PrimeFactors.LucasNormAllIndices

noncomputable def reading {R : Type*} [CommRing R] (r : R) (j : ℕ) :=
  1+(dickson 1 (1:R) j).eval (r-1)

theorem factorization {R : Type*} [CommRing R] (a : R) :
    (X^3-C a*X^2+C a*X-1:R[X])=(X-1)*(X^2-C (a-1)*X+1) := by
  rw [map_sub,map_one];ring

theorem map_reading {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (r : R) (j : ℕ) :
    f (reading r j)=reading (f r) j := by
  simp only [reading,map_add,map_one,←eval₂_hom,eval₂_eq_eval_map,map_dickson,map_sub]

private theorem recur {R : Type*} [CommRing R] (a : R) (j : ℕ) :
    reading a (j+2)=(a-1)*reading a (j+1)-reading a j+(3-a) := by
  simp only [reading,dickson_add_two,eval_sub,eval_mul,eval_X,C_1,eval_one];ring

theorem integer_reading (a : ℤ) (j : ℕ) : moment a a j=reading a j := by
  suffices all : ∀j,terms a a j=(reading a j,reading a (j+1),reading a (j+2)) from
    congrArg Prod.fst (all j)
  intro k;induction k with
  | zero=>simp [terms,reading,dickson_two,dickson];ring
  | succ k h=>
    rw [terms,h];simp only [Prod.mk.injEq,true_and]
    have x:=recur a k
    have y:=recur a (k+1)
    change a*reading a (k+2)-a*reading a (k+1)+reading a k=reading a (k+3)
    linear_combination x-y

noncomputable def hits (n j : ℕ) [NeZero n] :=
  (univ : Finset (ZMod n)).filter fun r=>reading r j=r

theorem mem_hits {n j : ℕ} [NeZero n] (a : ℤ) :
    (a:ZMod n)∈hits n j ↔ moment a a j ≡ a [ZMOD n] := by
  rw [hits,mem_filter,and_iff_right (mem_univ _),integer_reading,←ZMod.intCast_eq_intCast_iff]
  exact ((congrArg (·=(a:ZMod n)) (map_reading (Int.castRingHom (ZMod n)) a j)).symm).to_iff

private theorem two_ne {p : ℕ} [Fact p.Prime] (po : 2<p) : (2:ZMod p)≠0 :=
  fun e=>(Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp e)

private theorem param_data {p : ℕ} [Fact p.Prime] (po : 2<p) {a : ZMod p}
    (minus : a≠ -1) (three : a≠3) :
    let Q:=(a+1)⁻¹
    Q≠0 ∧ 1-4*Q≠0 ∧ ∀j,1<j → (reading a j=a ↔ Q∈choices 1 (j-1) ∨ Q∈choices 1 (j+1)) := by
  let Q:=(a+1)⁻¹
  have ap : a+1≠0:=by intro e;apply minus;linear_combination e
  have qn : Q≠0:=inv_ne_zero ap
  have qa : (a+1)*Q=1:=mul_inv_cancel₀ ap
  have dn : 1-4*Q≠0:=by
    intro e;apply three;linear_combination (a+1)*e+4*qa
  refine ⟨qn,dn,?_⟩
  let K:=LucasNormExactCount.Ext p
  let f:=algebraMap (ZMod p) K
  let D:=1-4*f Q
  have dd : D≠0:=by simpa only [D,map_sub,map_one,map_mul,map_ofNat] using (_root_.map_ne_zero f).mpr dn
  have two : (2:K)≠0:=by simpa only [map_ofNat] using (map_ne_zero f).mpr (two_ne po)
  obtain ⟨s,sq⟩:=IsAlgClosed.exists_pow_nat_eq D (by decide : 0<2)
  have sn : s≠0:=by rintro rfl;simp at sq;exact dd sq.symm
  let u:=(1+s)/2
  let v:=(1-s)/2
  have sum : u+v=1:=by dsimp only [u,v];field_simp;ring
  have prod : u*v=f Q:=by dsimp only [u,v];field_simp;dsimp only [D] at sq;linear_combination -sq
  have nz:=mul_ne_zero_iff.mp (prod ▸ (map_ne_zero f).mpr qn : u*v≠0)
  have uv : u-v≠0:=by
    have h : u-v=s:=by dsimp only [u,v];field_simp;ring
    rwa [h]
  let w:=u/v
  have wn : w≠0:=div_ne_zero nz.1 nz.2
  have z : w+w⁻¹=f a-1:=by
    have aq : (f a+1)*(u*v)=1:=by simpa only [map_mul,map_add,map_one,prod] using congrArg f qa
    dsimp only [w];rw [inv_div];field_simp [nz.1,nz.2]
    linear_combination (u+v+1)*sum-aq
  have choices_eq (j : ℕ) (jp : 0<j) : Q∈choices 1 j ↔ w^j=1 := by
    have tr : ((1:ℤ):K)=u+v:=by simpa only [Int.cast_one] using sum.symm
    have qm : ((Q.val:ℤ):K)=u*v:=by
      calc _=f (Q.val:ZMod p):=by rw [map_natCast,Int.cast_natCast]
           _=_:=by rw [ZMod.natCast_zmod_val,prod]
    have bin:=CyclotomicPascal.lucasU_identity u v tr qm j
    rw [choice_iff,←f.injective.eq_iff (b:=0)]
    rw [show (1:ZMod p)=((1:ℤ):ZMod p) by simp,←(ZMod.natCast_zmod_val Q)]
    rw [show (Q.val:ZMod p)=((Q.val:ℤ):ZMod p) by simp,at_norm,Nat.sub_add_cancel jp,map_intCast,map_zero]
    rw [←mul_eq_zero_iff_left uv,bin,sub_eq_zero]
    exact (div_eq_one_iff_eq (pow_ne_zero _ nz.2)).symm.trans ((congrArg (·=(1:K)) (div_pow u v j).symm).to_iff)
  intro j jp
  have fixed_w : w^j+(w^j)⁻¹=w+w⁻¹ ↔ w^j=w ∨ w^j=w⁻¹ := by
    have h (x : K) (xn : x≠0) : x*w*(x+x⁻¹-(w+w⁻¹))=(x-w)*(w*x-1) := by
      field_simp [xn,wn];ring
    rw [←sub_eq_zero,←mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ wn) wn),h _ (pow_ne_zero _ wn),mul_eq_zero,sub_eq_zero,sub_eq_zero]
    exact or_congr Iff.rfl (by rw [mul_comm,←eq_div_iff wn,one_div])
  rw [←f.injective.eq_iff,map_reading,reading,←z,dickson_one_one_eval_add_inv _ _ (mul_inv_cancel₀ wn),inv_pow]
  rw [show f a=1+(w+w⁻¹) by linear_combination -z,add_right_inj,fixed_w,
    choices_eq (j-1) (by omega),choices_eq (j+1) (by omega)]
  apply or_congr
  · have eq : w^(j-1)*w=w^j:=by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [←eq];exact mul_eq_right₀ wn
  · rw [pow_succ,←one_div,eq_div_iff wn]

end PrimeFactors.CubicReciprocalSlice
