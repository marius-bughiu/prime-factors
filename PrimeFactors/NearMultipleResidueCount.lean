import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Numbers whose multiple lies just below a radix multiple

In a complete period of length B, a multiplier of content g=gcd(m,B)
hits precisely g times the number of positive multiples of g in [1,J].
The period can be any positive integer.
-/
namespace PrimeFactors.NearMultipleResidueCount

open Finset
open scoped Classical

noncomputable def hits (X B J m : ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter (fun p => ∃ A : ℕ, 1≤A*B-p*m ∧ A*B-p*m≤J)

private theorem class_card {X B : ℕ} (bp : 0<B) (period : B∣X) [NeZero B] (y : ZMod B) :
    ((Ico X (2*X)).filter (fun p : ℕ => (p : ZMod B)=y)).card=X/B := by
  obtain ⟨K,rfl⟩ := period
  have eq : (Ico (B*K) (2*(B*K))).filter (fun p : ℕ => (p : ZMod B)=y) =
      (Ico K (2*K)).image (fun i => B*i+y.val) := by
    ext p
    simp only [mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨⟨lo,hi⟩,same⟩
      have rem : p%B=y.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val same
      refine ⟨p/B,⟨(Nat.le_div_iff_mul_le bp).mpr (by simpa only [mul_comm K] using lo),
        (Nat.div_lt_iff_lt_mul bp).mpr (by simpa only [Nat.mul_assoc,mul_comm K B] using hi)⟩,?_⟩
      rw [←rem,Nat.div_add_mod]
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      have yr := y.val_lt
      have l := Nat.mul_le_mul_left B lo
      have h := Nat.mul_le_mul_left B (show i+1≤2*K by omega)
      refine ⟨⟨by omega,by nlinarith⟩,?_⟩
      simp [Nat.cast_add,Nat.cast_mul]
  have inj : Function.Injective (fun i : ℕ => B*i+y.val) := by
    intro x z same
    exact Nat.eq_of_mul_eq_mul_left bp (Nat.add_right_cancel same)
  rw [eq,card_image_of_injective _ inj,Nat.card_Ico,Nat.mul_div_right _ bp]
  omega

private theorem fiber_card {X B m : ℕ} (bp : 0<B) (period : B∣X) (cop : m.Coprime B) (j : ℕ) :
    ((Ico X (2*X)).filter (fun p => B∣p*m+j)).card=X/B := by
  letI : NeZero B := ⟨bp.ne'⟩
  let w := ZMod.unitOfCoprime m cop
  let y : ZMod B := -(j:ZMod B)*(↑w⁻¹:ZMod B)
  have orient : y*(w:ZMod B)= -(j:ZMod B) := by simp [y,mul_assoc]
  have key (p : ℕ) : B∣p*m+j ↔ (p:ZMod B)=y := by
    rw [←ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_add,Nat.cast_mul,add_eq_zero_iff_eq_neg]
    change (p:ZMod B)*(w:ZMod B)= -_ ↔ _
    rw [←orient]
    exact ⟨w.isUnit.mul_right_cancel,fun e => congrArg (·*(w:ZMod B)) e⟩
  simp only [key]
  exact class_card bp period y

private theorem reduced_hit {B m g d k J p : ℕ} (gb : g*d=B) (gm : g*k=m) (gp : 0<g) :
    (∃ A : ℕ, 1≤A*B-p*m ∧ A*B-p*m≤J) ↔
      ∃ j∈Icc 1 (J/g), d∣p*k+j := by
  subst B m
  constructor
  · rintro ⟨A,pos,small⟩
    have mul (z t : ℕ) : z*(g*t)=g*(z*t) := by ring
    rw [mul,mul,←Nat.mul_sub] at pos small
    refine ⟨A*d-p*k,mem_Icc.mpr ⟨?_,?_⟩,⟨A,?_⟩⟩
    · by_contra! h
      rw [show A*d-p*k=0 by omega,mul_zero] at pos
      omega
    · exact (Nat.le_div_iff_mul_le gp).mpr (by simpa only [mul_comm g] using small)
    · have h : p*k≤A*d := by
        by_contra! no
        rw [Nat.sub_eq_zero_of_le no.le,mul_zero] at pos
        omega
      rw [Nat.add_sub_of_le h,mul_comm]
  · rintro ⟨j,hj,A,eq⟩
    obtain ⟨jp,js⟩ := mem_Icc.mp hj
    have gap : A*(g*d)=p*(g*k)+g*j := by
      calc A*(g*d)=g*(d*A) := by ring
           _ = _ := by rw [←eq]; ring
    refine ⟨A,?_⟩
    rw [gap,Nat.add_sub_cancel_left]
    exact ⟨by nlinarith,by simpa only [mul_comm g] using (Nat.le_div_iff_mul_le gp).mp js⟩

/-- Exact count over [X,2X) for a whole number of periods. The offsets
are strictly positive and the zero residue is excluded. -/
theorem exact_count {X B J m : ℕ} (period : B∣X) (small : J<B) :
    (hits X B J m).card = (X/B)*(m.gcd B)*(J/(m.gcd B)) := by
  let g := m.gcd B
  let d := B/g
  let k := m/g
  have bp : 0<B := by omega
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ bp
  have gb : g*d=B := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have gm : g*k=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have dp : 0<d := Nat.pos_of_mul_pos_left (gb ▸ bp)
  have cop : k.Coprime d := Nat.coprime_div_gcd_div_gcd gp
  have dj : J/g<d := (Nat.div_lt_iff_lt_mul gp).mpr (by rwa [mul_comm d,gb])
  have dB : d∣B := ⟨g,by rw [mul_comm,gb]⟩
  let fiber (j : ℕ) := (Ico X (2*X)).filter (fun p => d∣p*k+j)
  let menu := Icc 1 (J/g)
  have eq : hits X B J m = menu.biUnion fiber := by
    ext p
    simp only [hits,mem_filter,mem_biUnion,fiber]
    rw [reduced_hit gb gm gp]
    aesop
  have disjoint : (menu : Set ℕ).PairwiseDisjoint fiber := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro p ip jp
    have di := (mem_filter.mp ip).2
    have djv := (mem_filter.mp jp).2
    have same := (Nat.modEq_zero_iff_dvd.mpr di).trans (Nat.modEq_zero_iff_dvd.mpr djv).symm
    have ij := Nat.ModEq.add_left_cancel' (p*k) same
    have il := (mem_Icc.mp hi).2.trans_lt dj
    have jl := (mem_Icc.mp hj).2.trans_lt dj
    exact ne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] using ij)
  have cell (j : ℕ) : (fiber j).card=X/d := fiber_card dp (dB.trans period) cop j
  have quotient : X/d=(X/B)*g := by
    obtain ⟨K,rfl⟩ := period
    rw [Nat.mul_div_right _ bp,←gb,show g*d*K=d*(K*g) by ring,Nat.mul_div_right _ dp]
  rw [eq,card_biUnion disjoint]
  simp only [cell,sum_const,menu,Nat.card_Icc,nsmul_eq_mul]
  change ((J/g+1-1)*(X/d)) = _
  rw [Nat.add_sub_cancel,quotient,mul_comm]

theorem bound {X B J m : ℕ} (period : B∣X) (small : J<B) :
    (hits X B J m).card ≤ (X/B)*J := by
  rw [exact_count period small,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

end PrimeFactors.NearMultipleResidueCount
