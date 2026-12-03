import PrimeFactors.CubicHasseCharacter

/-! A direct congruence for the character sum of any smooth monic split
cubic. It rules out every Legendre parameter when p is 1 modulo four. -/
noncomputable section
namespace PrimeFactors.CubicHasseParametricCurvesSplit
open Polynomial Finset
open scoped Classical Polynomial
variable {p : ℕ} [Fact p.Prime]

noncomputable def splitPoly (a b c : ZMod p) := (X-C a)*(X-C b)*(X-C c)
noncomputable def total (a b c : ZMod p) : ℤ := ∑ x : ZMod p,quadraticChar (ZMod p) ((x-a)*(x-b)*(x-c))

private noncomputable def v (x : ZMod p) : ZMod 4 := (quadraticChar (ZMod p) x : ℤ)
private theorem signs {x y z : ZMod p} (a : x≠0) (b : y≠0) (c : z≠0) :
    v (x*y*z)=v x+v y+v z-2 := by
  simp only [v,map_mul,Int.cast_mul]
  rcases quadraticChar_dichotomy a with s|s <;> rcases quadraticChar_dichotomy b with t|t <;>
    rcases quadraticChar_dichotomy c with u|u <;> rw [s,t,u] <;> decide

private theorem twice {x : ZMod p} (nz : x≠0) : 2*v x=2 := by
  rcases quadraticChar_dichotomy nz with h|h <;> rw [v,h] <;> decide

private theorem zero_sum (a : ZMod p) (odd : p≠2) : (∑x : ZMod p,v (x-a))=0 := by
  have shift:=Equiv.sum_comp (Equiv.subRight a) (quadraticChar (ZMod p))
  change (∑ x : ZMod p,quadraticChar (ZMod p) (x-a))=_ at shift
  have eq:=quadraticChar_sum_zero (F:=ZMod p) (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p)≠2)
  simp only [v,←Int.cast_sum,shift,eq,Int.cast_zero]

theorem mod_four (res : p%4=1) (a b c : ZMod p) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (total a b c:ZMod 4)=2 := by
  have odd : p≠2:=by omega
  have two : (p:ZMod 4)=1:=by rw [←ZMod.natCast_mod p 4,res];rfl
  have m1 : quadraticChar (ZMod p) (-1)=1:= (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card,res];decide))
  have sym (x y : ZMod p) : v (x-y)=v (y-x):=by
    simp only [v,show x-y=(-1)*(y-x) by ring,map_mul,m1,one_mul]
  let sa:=2-v (a-b)-v (a-c)
  let sb:=2-v (b-a)-v (b-c)
  let sc:=2-v (c-a)-v (c-b)
  have term (x : ZMod p) : v ((x-a)*(x-b)*(x-c)) =
      v (x-a)+v (x-b)+v (x-c)-2 + (if a=x then sa else 0) +
      (if b=x then sb else 0) + (if c=x then sc else 0) := by
    have vz : v (0:ZMod p)=0:=by simp [v]
    by_cases xa : x=a
    · subst x;simp [sa,ab.symm,ac.symm,vz];ring
    by_cases xb : x=b
    · subst x;simp [sb,ab,bc.symm,vz];ring
    by_cases xc : x=c
    · subst x;simp [sc,ac,bc,vz];ring
    simp [Ne.symm xa,Ne.symm xb,Ne.symm xc,signs (sub_ne_zero.mpr xa) (sub_ne_zero.mpr xb) (sub_ne_zero.mpr xc)]
  have da:=twice (sub_ne_zero.mpr ab)
  have dc:=twice (sub_ne_zero.mpr ac)
  have db:=twice (sub_ne_zero.mpr bc)
  have corr : sa+sb+sc=0:=by
    dsimp only [sa,sb,sc];rw [sym b a,sym c a,sym c b]
    linear_combination -da-dc-db
  rw [total,Int.cast_sum]
  change (∑ x : ZMod p,v ((x-a)*(x-b)*(x-c)))=2
  simp_rw [term]
  simp only [sum_add_distrib,sum_sub_distrib,zero_sum _ odd,sum_const,card_univ,ZMod.card,nsmul_eq_mul,two,
    sum_ite_eq,mem_univ,if_true,zero_add,zero_sub,one_mul]
  rw [show -(2:ZMod 4)+sa+sb+sc= -2+(sa+sb+sc) by ring,corr]
  decide

private theorem abs_lt (a b c : ZMod p) : |total a b c|<(p:ℤ) := by
  have term (x : ZMod p) : |quadraticChar (ZMod p) ((x-a)*(x-b)*(x-c))|≤1-(if a=x then 1 else 0) := by
    by_cases e : a=x
    · subst x;simp
    rw [if_neg e,sub_zero]
    by_cases z : (x-a)*(x-b)*(x-c)=0
    · simp [z]
    rcases quadraticChar_dichotomy z with s|s <;> simp [s]
  calc _≤_ := Finset.abs_sum_le_sum_abs _ _
       _≤_ := sum_le_sum (fun x _=>term x)
       _<_ := by simp [sum_sub_distrib]

/-- Every distinct monic split cubic has nonzero Hasse invariant in
characteristic 1 mod 4, for every choice of its three rational roots. -/
theorem nonzero (res : p%4=1) (a b c : ZMod p) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (((splitPoly a b c)^((p-1)/2)).coeff (p-1))≠0 := by
  let h:=(p-1)/2
  have odd:= (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,e⟩:=odd
  have hp : p=2*h+1:=by dsimp [h];omega
  have d : (splitPoly a b c).natDegree≤3:=by unfold splitPoly;compute_degree
  have ch:=CubicHasseCharacter.character (by omega : p≠2) hp d
  simp only [splitPoly,eval_mul,eval_sub,eval_X,eval_C] at ch
  change (total a b c:ZMod p)= -(((splitPoly a b c)^h).coeff (2*h)) at ch
  intro z
  rw [show 2*h=p-1 by omega,z,neg_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at ch
  have lt:=abs_lt a b c
  rw [←Int.natCast_natAbs] at lt
  have small : (total a b c).natAbs < (p:ℤ).natAbs:=by exact_mod_cast lt
  have zero : total a b c=0:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ch small
  have impossible:=mod_four res a b c ab ac bc
  rw [zero,Int.cast_zero] at impossible
  exact (by decide : (0:ZMod 4)≠2) impossible

end PrimeFactors.CubicHasseParametricCurvesSplit
