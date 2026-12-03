import PrimeFactors.CubicDiscriminantFiberCRT
import PrimeFactors.ProjectiveWordMoments

/-! The signed bias of the trace-three row has a direct public expression. -/
namespace PrimeFactors.CubicDiscriminantFiberThree

open Finset CubicDiscriminantGate CubicDiscriminantFiber CubicDiscriminantFiberCRT
open scoped Classical
open private product_sum from PrimeFactors.ProjectiveWordMoments

theorem factor {R : Type*} [CommRing R] (s : R) :
    disc 3 s=(-4*s-15)*(s-3)^2:=by unfold disc;ring

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem local_bias (op : p≠2) :
    (∑s : ZMod p,quadraticChar (ZMod p) (disc 3 s))= -quadraticChar (ZMod p) (-3) := by
  let χ:=quadraticChar (ZMod p)
  have f : (-4:ZMod p)≠0:=by
    rw [neg_ne_zero,show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero (two_ne op) (two_ne op)
  let e:=(Equiv.mulLeft₀ (-4:ZMod p) f).trans (Equiv.subRight 15)
  have total : (∑s : ZMod p,χ (-4*s-15))=0:=by
    exact (e.sum_comp χ).trans (quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n]))
  have term (s : ZMod p) :
      χ (disc 3 s)+(if s=3 then χ (-27) else 0)=χ (-4*s-15):=by
    rw [factor,map_mul]
    by_cases eq:s=3
    · subst s;rw [sub_self,zero_pow (by decide : 2≠0),show χ 0=0 from quadraticChar_zero]
      norm_num
    · rw [if_neg eq,quadraticChar_sq_one' (sub_ne_zero.mpr eq),mul_one,add_zero]
  have sum:=congrArg (fun f : ZMod p→ℤ=>∑s,f s) (funext term)
  dsimp only at sum
  rw [sum_add_distrib,total] at sum
  simp only [sum_ite_eq',mem_univ,if_true] at sum
  have cut : χ (-27)=χ (-3):=by
    by_cases zero : (3:ZMod p)=0
    · rw [show (-27:ZMod p)= -(3^3) by norm_num,zero];simp
    · rw [show (-27:ZMod p)= -3*3^2 by norm_num,map_mul,quadraticChar_sq_one' zero,mul_one]
  rw [cut] at sum
  exact eq_neg_of_add_eq_zero_left sum

/-- The entire signed aggregate is available as one ordinary Jacobi symbol. -/
theorem signed_sum (op : p≠2) (oq : q≠2) (co : p.Coprime q) :
    (∑s : ZMod (p*q),jacobiSym (disc 3 (s.val:ℤ)) (p*q))=jacobiSym (-3) (p*q) := by
  let e:=ZMod.chineseRemainder co
  have cast (s : ZMod (p*q)) : e s=((s.val:ZMod p),(s.val:ZMod q)):=by
    have H:=congrArg e (ZMod.natCast_zmod_val s);rw [map_natCast] at H;exact H.symm
  have term (s : ZMod (p*q)) : jacobiSym (disc 3 (s.val:ℤ)) (p*q)=
      quadraticChar (ZMod p) (disc 3 (e s).1)*quadraticChar (ZMod q) (disc 3 (e s).2):=by
    rw [jacobiSym.mul_right,←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym,cast]
    simp only [legendreSym,disc,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  simp_rw [term]
  rw [product_sum co
    (fun s=>quadraticChar (ZMod p) (disc 3 s)) (fun s=>quadraticChar (ZMod q) (disc 3 s)),
    local_bias op,local_bias oq,jacobiSym.mul_right,←jacobiSym.legendreSym.to_jacobiSym,
    ←jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym]

/-- At the ramified prime the two formal singular values coincide. -/
theorem char_three : (singular (3:ZMod 3)).card=1 := by
  have eq : singular (3:ZMod 3)={0}:=by ext s;fin_cases s <;> decide +kernel
  rw [eq,card_singleton]

theorem contains_three {q : ℕ} [Fact q.Prime] (oq : q≠2) (nq : q≠3) (co : Nat.Coprime 3 q) :
    (zeros 3 q 3).card=q+4 := by
  have H:=CubicDiscriminantFiberCRT.count co 3
  simp only [Int.cast_ofNat,char_three,trace_three oq nq] at H
  omega

end PrimeFactors.CubicDiscriminantFiberThree
