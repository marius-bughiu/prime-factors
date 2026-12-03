import PrimeFactors.CubicHasseContent

/-! A consecutive window attaining the public bound at N=35. -/
noncomputable section
namespace PrimeFactors.CubicHasseContentExample
open Polynomial Finset CubicHasseContent CubicHasseCoefficient CubicHasseSeparation
open scoped Polynomial Classical
open private local_read from PrimeFactors.CubicHasseSeparation
open private value_dvd combine from PrimeFactors.CubicHasseContent

private def curve (R : Type*) [CommRing R] : R[X] := X^3+X

private lemma deg : (curve ℤ).natDegree≤3 := by unfold curve;compute_degree
private lemma red (r : ℕ) : reduction (curve ℤ) r=curve (ZMod r) := by simp [curve,reduction]

private lemma square (R : Type*) [CommRing R] :
    (curve R)^2=monomial 6 1+monomial 4 2+monomial 2 1 := by
  simp only [curve,←C_mul_X_pow_eq_monomial,map_one,map_ofNat]
  ring

private lemma cube (R : Type*) [CommRing R] :
    (curve R)^3=monomial 9 1+monomial 7 3+monomial 5 3+monomial 3 1 := by
  simp only [curve,←C_mul_X_pow_eq_monomial,map_one,map_ofNat]
  ring

private lemma reductions (c : ℤ) :
    (reading (curve ℤ) 35 c : ZMod 5)=2*((c:ZMod 5)-(c:ZMod 5)^3) ∧
    (reading (curve ℤ) 35 c : ZMod 7)=0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · rw [show 35=5*7 by decide,local_read (p:=5) (q:=7) (h:=2) (k:=3) rfl rfl deg,red,square]
    norm_num [shift,cube,map_add,hasseDeriv_monomial,eval_monomial,coeff_monomial,Nat.choose]
    ring_nf
    left
    rw [show (21:ZMod 5)=1 by decide +kernel +revert,show (84:ZMod 5)= -1 by decide +kernel +revert]
    ring
  · rw [show 35=7*5 by decide,local_read (p:=7) (q:=5) (h:=3) (k:=2) rfl rfl deg,red,cube]
    norm_num [coeff_monomial]

private lemma at_seven (d : ℕ) : 7 ∣ window (curve ℤ) 35 4 d := by
  rw [window,Nat.dvd_gcd_iff,Finset.dvd_gcd_iff]
  exact ⟨by decide,fun j _ => (value_dvd _).mpr (reductions _).2⟩

private lemma at_five (d : ℕ) :
    5 ∣ window (curve ℤ) 35 4 d ↔ ∀j≤d, 2*((4+(j:ℕ):ZMod 5)-(4+(j:ℕ):ZMod 5)^3)=0 := by
  rw [window,Nat.dvd_gcd_iff,and_iff_right (by decide : 5∣35),Finset.dvd_gcd_iff]
  simp only [mem_range,Nat.lt_succ_iff,value_dvd,(reductions _).1,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]

/-- At translations 4,5,6 the bounded gcd is still 35. Including 7
gives 7, so deleting the final reading fails in general. -/
theorem sharp : cutoff 35=3 ∧ window (X^3+X) 35 4 2=35 ∧ window (X^3+X) 35 4 3=7 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have yes : 5∣window (curve ℤ) 35 4 2 := (at_five 2).mpr (by
    intro j le;interval_cases j <;> decide +kernel)
  have no : ¬5∣window (curve ℤ) 35 4 3 := fun e => (by decide +kernel +revert :
    ¬2*((4+(3:ℕ):ZMod 5)-(4+(3:ℕ):ZMod 5)^3)=0) ((at_five 3).mp e 3 le_rfl)
  have eval (d : ℕ) : window (curve ℤ) 35 4 d=(if 5∣window (curve ℤ) 35 4 d then 5 else 1)*7 := by
    simpa only [if_pos (at_seven d)] using
      (combine (p:=5) (q:=7) (d:=window (curve ℤ) 35 4 d) (P:=5∣window (curve ℤ) 35 4 d)
        (Q:=7∣window (curve ℤ) 35 4 d) (by decide) (Nat.gcd_dvd_left ..) Iff.rfl Iff.rfl)
  exact ⟨by decide +kernel,by simpa only [if_pos yes] using eval 2,by simpa only [if_neg no] using eval 3⟩

end PrimeFactors.CubicHasseContentExample
