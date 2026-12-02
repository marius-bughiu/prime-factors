import PrimeFactors.CenteredJacobiIncrements
import PrimeFactors.PrefixSignPrimeFrequency

/-! # Signed local observations and the unresolved factor-sum sign

Reflection preserves the full rational parity profile and the public product
remainder. Once the public modulus covers the local Jacobi wheel, the exact
signed increments of any prescribed finite radius also agree. -/

namespace PrimeFactors.CenteredGridSignAmbiguity

open CenteredJacobiIncrements JacobiEighthParity FiniteRationalPrefixAmbiguity
open PrefixSignPrimeFrequency
open private PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix

/-- Every eligible input with factors coprime to the wheel has arbitrarily
large opposite-sign companions matching its exact local increments and all
rational parity readings supported by the wheel. -/
theorem companions {p q T R : ℕ} [NeZero T] (pp : p.Prime) (qp : q.Prime) (different : p≠q)
    (pu : p.Coprime T) (qu : q.Coprime T) (gate : (p*q)%8=1) (eight : 8∣T)
    (covers : wheel R ∣ T) (B : ℕ) :
    ∃ a b : ℕ, B<a ∧ a<b ∧ a.Prime ∧ b.Prime ∧ a*b≡p*q [MOD T] ∧
      positive a b = !positive p q ∧
      (∀ d : ℕ, 0<d → d*2∣T → ∀ j : ℕ,
        (characterSum (p*q) (j*(p*q)/d):ZMod 2) = (characterSum (a*b) (j*(a*b)/d):ZMod 2)) ∧
      ∀ j : ℕ, ∀ t : ℤ, t.natAbs≤R → increment (p*q) j t = increment (a*b) j t := by
  obtain ⟨a,b,large,lt,ap,bp,product,sum,profile⟩ :=
    matching_product pp qp different pu qu B
  have ga : (a*b)%8=1 := (show (a*b)%8=(p*q)%8 from product.of_dvd eight).trans gate
  have div := Nat.mod_eq_zero_of_dvd (eight.trans sum)
  have both := PrimeFactors.TripledDyadicPrefix.equal_low p q gate
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by rintro rfl; omega))
  refine ⟨a,b,large,lt,ap,bp,product,?_,profile,?_⟩
  · simp only [positive]
    by_cases sign : (p+q)%8=2
    · simp [sign,show (a+b)%8 ≠ 2 by omega]
    · simp [sign,show (a+b)%8 = 2 by omega]
  · exact fun j t within => periodic (pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ qp.pos))
      (ap.one_lt.trans_le (Nat.le_mul_of_pos_right _ bp.pos)) gate ga
      (product.of_dvd covers).symm j t within

/-- Opposite sums occur above every bound even when each product must have
two distinct factors of the same bit width. In addition to the signed
local window, the observer may supply any finite set of rational grids. -/
theorem balanced (D : Finset ℕ) (valid : ∀ d ∈ D, 0<d) (M B R : ℕ) (mp : 0<M) :
    ∃ p q a b : ℕ, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      Nat.log 2 p=Nat.log 2 q ∧ Nat.log 2 a=Nat.log 2 b ∧ p*q≡a*b [MOD M] ∧
      (p+q)%512=2 ∧ (a+b)%512=510 ∧
      (∀ d ∈ D, ∀ j : ℕ, (characterSum (p*q) (j*(p*q)/d):ZMod 2) =
        (characterSum (a*b) (j*(a*b)/d):ZMod 2)) ∧
      ∀ j : ℕ, ∀ t : ℤ, t.natAbs≤R → increment (p*q) j t = increment (a*b) j t := by
  let T:=M*wheel R
  have tp : 0<T := Nat.mul_pos mp (wheel_pos R)
  obtain ⟨p,q,pB,pq,pp,qp,pWidth,pClass,pOne,pSum,pGrid⟩ :=
    signed_products D valid T B tp false
  obtain ⟨a,b,aB,ab,ap,bp,aWidth,aClass,aOne,aSum,aGrid⟩ :=
    signed_products D valid T B tp true
  have product := pClass.trans aClass.symm
  refine ⟨p,q,a,b,pB,pq,aB,ab,pp,qp,ap,bp,pWidth,aWidth,product.of_dvd (dvd_mul_right ..),
    pSum,aSum,fun d hd j => (pGrid d hd j).trans (aGrid d hd j).symm,?_⟩
  exact fun j t within => periodic
    (pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ qp.pos))
    (ap.one_lt.trans_le (Nat.le_mul_of_pos_right _ bp.pos))
    (pOne.of_dvd (by decide : 8∣512)) (aOne.of_dvd (by decide : 8∣512))
    (product.of_dvd (dvd_mul_left ..)) j t within

end PrimeFactors.CenteredGridSignAmbiguity
