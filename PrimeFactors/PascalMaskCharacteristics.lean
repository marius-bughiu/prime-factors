import PrimeFactors.PascalFieldDenominator
import PrimeFactors.PascalCyclotomicUnits

/-! The exact cyclic order of the Pascal unit decisions in every characteristic. -/
namespace PrimeFactors.PascalMaskCharacteristics

open Finset Polynomial PascalLucasBlockProduct PascalFieldDenominator
open scoped Classical Polynomial

private theorem selected_eq {p q : ℕ} (pos : 0<q) :
    liveBlocks p q = selected p (q-1) := by
  simp only [liveBlocks,selected,Nat.sub_add_cancel pos]

/-- Every local block factor in the Lucas decomposition is a cyclotomic unit
over the integers, and the same identity holds over any commutative ring. -/
theorem integral_coprime (R : Type*) [CommRing R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    IsCoprime (cyclotomic q R) (indicator R (liveBlocks p q)) := by
  rw [selected_eq hq.pos]
  change IsCoprime _ (F p (q-1) (X:R[X]))
  rw [product hp _ _ (Nat.lt_pow_succ_log_self hp.one_lt (q-1))]
  apply IsCoprime.prod_right
  intro i _
  apply (PascalCyclotomicUnits.block R hq _ _).symm
  · have small := Nat.mod_lt ((q-1)/p^i) hp.pos
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro dv
    exact Nat.not_dvd_of_pos_of_lt hp.pos lt (hq.dvd_of_dvd_pow dv)

/-- The only possible change of order across coefficient fields is one;
its occurrence is exactly the vanishing of the digit product. -/
theorem order (K : Type*) [Field K] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    IsLeast {d : ℕ | ∃ V : K[X], V≠0 ∧ V.natDegree=d ∧
      X^(p*q)-1 ∣ indicator K (PascalValuationBlocks.units (p*q))*V}
      (p*(q-1) + if ((((p.digits (q-1)).map (fun d=>d+1)).prod : ℕ) : K)=0 then 0 else 1) := by
  have result := pascal_least_order hp hq lt (integral_coprime K hp hq lt)
  rwa [selected_eq hq.pos,count hp] at result

/-- At a balanced ratio the shorter word has two blocks of q-p units. -/
theorem balanced_count {p q : ℕ} (hp : p.Prime) (lt : p<q) (band : q<2*p) :
    (liveBlocks p q).card=2*(q-p) := by
  rw [selected_eq (by omega : 0<q)]
  have rem : (q-1)%p=q-p-1 := by
    rw [Nat.mod_eq_sub_mod (by omega : p≤q-1),Nat.mod_eq_of_lt (by omega)]
    omega
  have div : (q-1)/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have row := step hp (q-1) (1:ℕ)
  have one := step hp 1 (1:ℕ)
  have pd := hp.one_lt
  simp only [one_pow,at_one,geometric_one,Nat.cast_id,rem,div] at row
  have base := at_one (R:=ℕ) p 0
  rw [zero hp] at base
  simp only [one_pow,at_one,geometric_one,Nat.cast_id,Nat.mod_eq_of_lt pd,
    Nat.div_eq_of_lt pd,←base] at one
  rw [one] at row
  omega

/-- In characteristic two, the balanced prime ratio always gives the
smaller of the two orders, even if the digit pattern is unknown. -/
theorem balanced_binary {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (band : q<2*p) :
    IsLeast {d : ℕ | ∃ V : (ZMod 2)[X], V≠0 ∧ V.natDegree=d ∧
      X^(p*q)-1 ∣ indicator (ZMod 2) (PascalValuationBlocks.units (p*q))*V}
      (p*q-p) := by
  have res := pascal_least_order hp hq lt (integral_coprime (ZMod 2) hp hq lt)
  have zero : ((2*(q-p) : ℕ) : ZMod 2)=0 := by
    rw [Nat.cast_mul]
    change (2:ZMod 2)*_=0
    rw [show (2:ZMod 2)=0 by decide,zero_mul]
  rw [balanced_count hp lt band,if_pos zero] at res
  simpa [Nat.mul_sub] using res

end PrimeFactors.PascalMaskCharacteristics
