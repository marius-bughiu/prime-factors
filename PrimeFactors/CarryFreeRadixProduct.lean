import PrimeFactors.BoundedMultiplierPrimeControl

/-! # Recovering two factors from a carry-free radix product

When the constant and linear coefficients do not carry in base B, the
product exposes the coefficients of two linear factors multiplied as
polynomials. Their discriminant determines the two mixed products.
-/
namespace PrimeFactors.CarryFreeRadixProduct

def high (B N : ℕ) := N/B^2
def middle (B N : ℕ) := N/B%B
def low (B N : ℕ) := N%B

/-- Larger of the two mixed products when the product has no carries. -/
def cross (B N : ℕ) :=
  let S := middle B N
  (S + (S^2 - 4*high B N*low B N).sqrt)/2

def readout (B N : ℕ) := N.gcd (high B N*B + cross B N)

/-- The high coefficient is a quotient, so it need not fit in one digit. -/
theorem digits {B N a b c d : ℕ} (given : N=(a*B+b)*(c*B+d))
    (lowBound : b*d<B) (middleBound : a*d+b*c<B) :
    high B N = a*c ∧ middle B N = a*d+b*c ∧ low B N = b*d := by
  have pos : 0<B := by omega
  have expansion : N=b*d+B*(a*d+b*c+B*(a*c)) := by rw [given]; ring
  have quotient : N/B=a*d+b*c+B*(a*c) := by
    rw [expansion,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lowBound,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [high,pow_two,←Nat.div_div_eq_div_mul,quotient,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt middleBound,zero_add]
  · rw [middle,quotient,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt middleBound]
  · rw [low,expansion,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lowBound]

private theorem larger_root (x y : ℕ) :
    (x+y+((x+y)^2-4*(x*y)).sqrt)/2=max x y := by
  wlog le : x≤y generalizing x y
  · simpa only [add_comm y x,mul_comm y x,max_comm y x] using this y x (le_of_not_ge le)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have discr : (x+(x+t))^2-4*(x*(x+t))=t^2 := Nat.sub_eq_of_eq_add (by ring)
  rw [discr,Nat.sqrt_eq',max_eq_right (by omega)]
  omega

theorem larger_cross {B N a b c d : ℕ} (given : N=(a*B+b)*(c*B+d))
    (lowBound : b*d<B) (middleBound : a*d+b*c<B) :
    cross B N = max (a*d) (b*c) := by
  obtain ⟨A,S,C⟩ := digits given lowBound middleBound
  unfold cross
  rw [S,A,C,show 4*(a*c)*(b*d)=4*(a*d*(b*c)) by ring]
  exact larger_root _ _

/-- The factor on either side is selected by the ordering of the cross
products. Coprimality with each leading block suffices for exact recovery. -/
theorem readout_eq {p q a b c d B : ℕ} (pEq : p=a*B+b) (qEq : q=c*B+d)
    (copA : p.Coprime a) (copC : q.Coprime c) (lowBound : b*d<B)
    (middleBound : a*d+b*c<B) :
    readout B (p*q) = if b*c≤a*d then q else p := by
  have given : p*q=(a*B+b)*(c*B+d) := by rw [pEq,qEq]
  rw [readout,(digits given lowBound middleBound).1,larger_cross given lowBound middleBound]
  split_ifs with h
  · rw [max_eq_left h,show a*c*B+a*d=a*q by rw [qEq]; ring,
      Nat.gcd_mul_right,copA.gcd_eq_one,one_mul]
  · rw [max_eq_right (le_of_not_ge h),show a*c*B+b*c=p*c by rw [pEq]; ring,
      Nat.gcd_mul_left,copC.gcd_eq_one,mul_one]

theorem recovers {p q a b c d B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pEq : p=a*B+b) (qEq : q=c*B+d) (ap : 0<a) (cp : 0<c)
    (smallA : a<p) (smallC : c<q) (lowBound : b*d<B) (middleBound : a*d+b*c<B) :
    readout B (p*q)=p ∨ readout B (p*q)=q := by
  have copA := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ap smallA)
  have copC := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cp smallC)
  rw [readout_eq pEq qEq copA copC lowBound middleBound]
  split_ifs <;> simp

/-- The public readout at the original radix gives the smaller prime in
the previously constructed full-width product. -/
theorem synthetic_readout :
    readout (2^995) BoundedMultiplierPrimeControl.N = BoundedMultiplierPrimeControl.p := by
  let a := 12518*32837
  let c := 11286*42447
  have pEq : BoundedMultiplierPrimeControl.p=a*2^995+12519 := by decide +kernel
  have qEq : BoundedMultiplierPrimeControl.q=c*2^995+11287 := by decide +kernel
  change readout _ (BoundedMultiplierPrimeControl.p*BoundedMultiplierPrimeControl.q)=_
  rw [readout_eq pEq qEq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel), if_neg (by decide +kernel)]

end PrimeFactors.CarryFreeRadixProduct
