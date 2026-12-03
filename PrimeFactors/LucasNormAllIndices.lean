import PrimeFactors.LucasNormExactCount

/-! Count all norm parameters of fixed nonzero trace at any positive index. -/
namespace PrimeFactors.LucasNormAllIndices

open Finset Polynomial LucasNormPolynomial LucasNormExactCount VariableLucasRank
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private theorem repeated {K : Type*} [Field K] (b : K) (j : ℕ) :
    (poly (2*b) j).eval (b^2)=((j+1:ℕ):K)*b^j := by
  induction j using Nat.twoStepInduction with
  | zero=>simp [poly]
  | one=>simp [poly]
  | more n h u=>
    rw [poly,eval_sub,eval_mul,eval_mul,eval_C,eval_X,h,u];push_cast
    rw [pow_succ b (n+1),pow_succ b n];ring

private theorem local_data {a q : ZMod p} (po : 2<p) (qn : q≠0) (dn : a^2-4*q≠0) :
    ∃r : ℕ,(r∣p-1 ∨ r∣p+1) ∧ ∀j : ℕ,0<j → (q∈choices a j ↔ r∣j) := by
  let P:ℤ:=a.val;let Q:ℤ:=q.val
  have pcast : (P:ZMod p)=a:=by simp [P]
  have qcast : (Q:ZMod p)=q:=by simp [Q]
  have dcast : (discriminant P Q:ZMod p)=a^2-4*q:=by simp [discriminant,pcast,qcast]
  have pd : (discriminant P Q:ZMod p)≠0:=dcast ▸ dn
  obtain ⟨r,R,T⟩:=local_rank P Q Fact.out po (qcast ▸ qn) pd
  refine ⟨r,?_,fun j jp=>?_⟩
  · unfold index at R;split at R <;> tauto
  · rw [←pcast,←qcast,←dvd_iff_choice P Q jp,T]

/-- The nonzero trace and both group orders determine the entire answer.
One additional repeated-root norm passes precisely at multiples of p. -/
theorem exact_count (po : 2<p) {a : ZMod p} (an : a≠0) {j : ℕ} (jp : 0<j) :
    (choices a j).card=(j.gcd (p-1)-1)/2+(j.gcd (p+1)-1)/2+(if p∣j then 1 else 0) := by
  let m:=j.gcd (p-1);let n:=j.gcd (p+1)
  have mp : 0<m:=Nat.gcd_pos_of_pos_left _ jp
  have np : 0<n:=Nat.gcd_pos_of_pos_left _ jp
  have ⟨mc,M⟩:=LucasNormExactCount.exact_count true po an mp (Nat.gcd_dvd_right ..)
  have ⟨nc,N⟩:=LucasNormExactCount.exact_count false po an np (Nat.gcd_dvd_right ..)
  have two : (2:ZMod p)≠0:=fun eq=>(Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp eq)
  let b:=a/2
  have bn : b≠0:=div_ne_zero an two
  have twice : 2*b=a:=by dsimp only [b];field_simp
  have dz : a^2-4*b^2=0:=by rw [←twice];ring
  have only {q : ZMod p} (zero : a^2-4*q=0) : q=b^2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2:ZMod p)^2*(q-b^2)=0 by linear_combination dz-zero)).resolve_left (pow_ne_zero _ two)
  have ram : b^2∈choices a j ↔ p∣j := by
    rw [choice_iff,←twice,repeated,Nat.sub_add_cancel jp,mul_eq_zero,or_iff_left (pow_ne_zero _ bn)]
    exact ZMod.natCast_zmod_eq_zero_iff_dvd ..
  let B:=if p∣j then {b^2} else (∅ : Finset (ZMod p))
  have memB (q : ZMod p) : q∈B ↔ p∣j ∧ q=b^2:=by by_cases h : p∣j <;> simp [B,h]
  have extendsTo {t : ℕ} (tp : 0<t) (tj : t∣j) (q : ZMod p) (ok : q≠0 ∧ a^2-4*q≠0)
      (v : q∈choices a t) : q∈choices a j:=by
    obtain ⟨r,_,rank⟩:=local_data po ok.1 ok.2
    exact (rank j jp).mpr (((rank t tp).mp v).trans tj)
  have full : choices a j=(choices a m ∪ choices a n) ∪ B := by
    ext q;simp only [mem_union,memB]
    constructor
    · intro v
      by_cases zero : a^2-4*q=0
      · have eq:=only zero;exact Or.inr ⟨ram.mp (eq ▸ v),eq⟩
      · have qn : q≠0:=by rintro rfl;have h:=choice_iff.mp v;rw [at_zero] at h;exact pow_ne_zero _ an h
        obtain ⟨r,(rM|rN),rank⟩:=local_data po qn zero
        · exact Or.inl (Or.inl ((rank m mp).mpr (Nat.dvd_gcd ((rank j jp).mp v) rM)))
        · exact Or.inl (Or.inr ((rank n np).mpr (Nat.dvd_gcd ((rank j jp).mp v) rN)))
    · rintro ((u|v)|⟨div,rfl⟩)
      · exact extendsTo mp (Nat.gcd_dvd_left ..) q ⟨(M q u).1,(M q u).2.1⟩ u
      · exact extendsTo np (Nat.gcd_dvd_left ..) q ⟨(N q v).1,(N q v).2.1⟩ v
      · exact ram.mpr div
  have dis : Disjoint (choices a m) (choices a n):=Finset.disjoint_left.mpr (by
    intro q u v;have pos:=(M q u).2.2;have neg:=(N q v).2.2
    have bad : (1:ZMod p)= -1:=pos.symm.trans neg
    exact two (by linear_combination bad))
  have sep : Disjoint (choices a m ∪ choices a n) B:=Finset.disjoint_left.mpr (by
    intro q h r;obtain ⟨_,rfl⟩:=(memB _).mp r
    rcases mem_union.mp h with u|v
    · exact (M _ u).2.1 dz
    · exact (N _ v).2.1 dz)
  rw [full,card_union_of_disjoint sep,card_union_of_disjoint dis,mc,nc]
  by_cases h : p∣j <;> simp [B,h,m,n]

end PrimeFactors.LucasNormAllIndices
