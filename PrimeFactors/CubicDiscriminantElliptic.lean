import PrimeFactors.CubicDiscriminantFiberThree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine

/-! The Weierstrass curve of a complete signed cubic-discriminant row. -/
namespace PrimeFactors.CubicDiscriminantElliptic

open Finset CubicDiscriminantGate
open scoped Classical
open private product_sum from PrimeFactors.ProjectiveWordMoments

def model {R : Type*} [CommRing R] (r : R) : WeierstrassCurve R :=
  ⟨0,r^2,0,-72*r,-64*r^3-432⟩

def rhs {R : Type*} [CommRing R] (r x : R) := x^3+r^2*x^2-72*r*x-64*r^3-432

theorem equation {R : Type*} [CommRing R] (r x y : R) :
    (model r).toAffine.Equation x y ↔ y^2=rhs r x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [model,rhs];ring_nf

theorem scale {R : Type*} [CommRing R] (r s : R) : rhs r (-4*s)=16*disc r s:=by
  unfold rhs disc;ring

theorem quantities {R : Type*} [CommRing R] (r : R) :
    (model r).c₄=16*r*(r^3+216) ∧ (model r).Δ=4096*(r^3-27)^3 := by
  simp only [model,WeierstrassCurve.c₄,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  constructor <;> ring

theorem good {F : Type*} [Field F] (two : (2:F)≠0) (r : F) :
    (model r).IsElliptic ↔ r^3≠27 := by
  rw [WeierstrassCurve.isElliptic_iff,(quantities r).2,isUnit_iff_ne_zero,mul_ne_zero_iff]
  have c : (4096:F)≠0:=by rw [show (4096:F)=2^12 by norm_num];exact pow_ne_zero _ two
  simp [c,sub_ne_zero]

theorem invariant {F : Type*} [Field F] (two : (2:F)≠0) (r : F) [(model r).IsElliptic] :
    (model r).j=(r*(r^3+216)/(r^3-27))^3 := by
  have nz:=sub_ne_zero.mpr ((good two r).mp inferInstance)
  have c : (4096:F)≠0:=by rw [show (4096:F)=2^12 by norm_num];exact pow_ne_zero _ two
  rw [WeierstrassCurve.j,Units.val_inv_eq_inv_val,WeierstrassCurve.coe_Δ',(quantities r).1,(quantities r).2]
  field_simp;ring

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def bias {p : ℕ} [Fact p.Prime] (r : ZMod p) :=
  ∑s : ZMod p,quadraticChar (ZMod p) (disc r s)

noncomputable def reading (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (r : ℤ) :=
  ∑s : ZMod (p*q),jacobiSym (disc r (s.val:ℤ)) (p*q)

/-- The point at infinity together with all affine solutions to this model. -/
noncomputable def points {p : ℕ} [Fact p.Prime] (r : ZMod p) :=
  1+(univ.filter fun z : ZMod p×ZMod p=>(model r).toAffine.Equation z.1 z.2).card

private theorem four (op : p≠2) : (4:ZMod p)≠0:=by
  rw [show (4:ZMod p)=2^2 by ring];exact pow_ne_zero _ (two_ne op)

theorem as_model (op : p≠2) (r : ZMod p) :
    (∑x : ZMod p,quadraticChar (ZMod p) (rhs r x))=bias r := by
  let e:=Equiv.mulLeft₀ (-4:ZMod p) (neg_ne_zero.mpr (four op))
  rw [←Equiv.sum_comp e (fun x=>quadraticChar (ZMod p) (rhs r x))]
  apply sum_congr rfl;intro s _
  change quadraticChar (ZMod p) (rhs r (-4*s))=_
  rw [scale,map_mul,show (16:ZMod p)=4^2 by ring,quadraticChar_sq_one' (four op),one_mul]

/-- At every good fiber the signed sum is the negative Frobenius trace.
The counting identity itself also works on singular fibers. -/
theorem point_count (op : p≠2) (r : ZMod p) : (points r:ℤ)=p+1+bias r := by
  have ch : ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have fiber (x : ZMod p) : (∑y : ZMod p,if (model r).toAffine.Equation x y then (1:ℤ) else 0)=
      quadraticChar (ZMod p) (rhs r x)+1 := by
    simp_rw [equation,sum_boole]
    simpa only [Set.toFinset_card,Fintype.card_subtype] using quadraticChar_card_sqrts ch (rhs r x)
  simp only [points,Nat.cast_add,Nat.cast_one,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Fintype.sum_prod_type,fiber,sum_add_distrib,as_model op,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem product (co : p.Coprime q) (r : ℤ) : reading p q r=bias (r:ZMod p)*bias (r:ZMod q) := by
  let e:=ZMod.chineseRemainder co
  have cast (s : ZMod (p*q)) : e s=((s.val:ZMod p),(s.val:ZMod q)):=by
    have H:=congrArg e (ZMod.natCast_zmod_val s);rw [map_natCast] at H;exact H.symm
  have term (s : ZMod (p*q)) : jacobiSym (disc r (s.val:ℤ)) (p*q)=
      quadraticChar (ZMod p) (disc (r:ZMod p) (e s).1)*quadraticChar (ZMod q) (disc (r:ZMod q) (e s).2):=by
    rw [jacobiSym.mul_right,←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym,cast]
    simp only [legendreSym,disc,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  unfold reading bias;simp_rw [term];exact product_sum co (fun s=>quadraticChar (ZMod p) (disc (r:ZMod p) s))
    (fun s=>quadraticChar (ZMod q) (disc (r:ZMod q) s))

/-- Each singular trace at an odd prime other than three reduces to trace three
by rescaling the two coefficients with inverse cube roots of unity. -/
theorem bad_bias (op : p≠2) (np : p≠3) (r : ZMod p) (bad : r^3=27) :
    bias r= -quadraticChar (ZMod p) (-3) := by
  have three : (3:ZMod p)≠0:=by
    intro h;exact np ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
      ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp h))
  let a:=r/3
  have cube : a^3=1:=by dsimp only [a];rw [div_pow,bad,show (27:ZMod p)=3^3 by ring,div_self (pow_ne_zero _ three)]
  have nz : a≠0:=by rintro h;rw [h] at cube;norm_num at cube
  have ra:r=3*a:=by dsimp only [a];field_simp
  have twist (s : ZMod p) : disc r (a^2*s)=disc 3 s:=by
    rw [ra];unfold disc
    linear_combination (9*s^2-4*s^3)*(a^3+1)*cube+(54*s-108)*cube
  let e:=Equiv.mulLeft₀ (a^2) (pow_ne_zero _ nz)
  rw [bias,←Equiv.sum_comp e (fun s=>quadraticChar (ZMod p) (disc r s))]
  simpa only [e,Equiv.mulLeft₀_apply,twist] using CubicDiscriminantFiberThree.local_bias (p:=p) op

/-- A public simultaneous singularity reduces the whole row to one Jacobi
evaluation even when the trace is not literally three. -/
theorem public_bad (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3)
    (r : ℤ) (bad : (p:ℤ)*q ∣ r^3-27) : reading p q r=jacobiSym (-3) (p*q) := by
  have localBad {v : ℕ} (dv : (v:ℤ) ∣ (p:ℤ)*q) : (r:ZMod v)^3=27:=by
    have H:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mpr (dv.trans bad)
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat,sub_eq_zero] using H
  rw [product co,bad_bias op np _ (localBad (dvd_mul_right ..)),
    bad_bias oq nq _ (localBad (dvd_mul_left ..)),neg_mul_neg,jacobiSym.mul_right,
    ←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym]

end PrimeFactors.CubicDiscriminantElliptic
