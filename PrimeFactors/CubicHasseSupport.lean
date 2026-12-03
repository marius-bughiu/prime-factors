import PrimeFactors.CubicHasseFrobenius
import PrimeFactors.CubicHasseSextic

/-! Coprime indices vanish in the public translation polynomial. For a
mixed j=0 pair, the first nonzero coefficient has index twice the prime
that is one modulo three. -/
noncomputable section
namespace PrimeFactors.CubicHasseSupport
open Polynomial CubicHasseCoefficient CubicHasseFrobenius CubicHasseSextic
open scoped Polynomial
open private product_half choose_unit from PrimeFactors.TranslatedHasse

/-- Coefficients at exponents coprime to the public odd index vanish
for any input polynomial, with no bound on its degree. -/
theorem coprime_zero {n h j : ℕ} (size : n=2*h+1) (pos : 0<j) (cop : j.Coprime n)
    (F : (ZMod n)[X]) : (shift F h).coeff j=0 := by
  have d : derivative (shift F h)=0 := by
    have H:=congrArg (fun L : (ZMod n)[X]→ₗ[ZMod n](ZMod n)[X] => L (F^h))
      (hasseDeriv_comp (R:=ZMod n) 1 (2*h))
    dsimp only [LinearMap.comp_apply,LinearMap.smul_apply] at H
    rw [hasseDeriv_one',Nat.choose_one_right,show 1+2*h=n by omega,nsmul_eq_mul] at H
    simpa [shift] using H
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have w:=congrArg (fun G : (ZMod n)[X]=>G.coeff i) d
  simp only [coeff_derivative,coeff_zero] at w
  have u:=(ZMod.isUnit_iff_coprime (i+1) n).mpr cop
  exact u.mul_left_eq_zero.mp (by simpa only [Nat.cast_add,Nat.cast_one] using w)

/-- Modulo q, the polynomial begins at 2q, with a nonzero coefficient
there. Modulo p the entire polynomial is zero. -/
theorem first_index {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (hq : q=2*k+1) (split : q%3=1) (band : 3*a+2<q) {b : ℤ} (unit : (b:ZMod q)≠0) :
    let h:=(p*q-1)/2
    let P:=shift (model (b:ZMod p)) h
    let Q:=shift (model (b:ZMod q)) h
    P=0 ∧ (∀ j<2*q,Q.coeff j=0) ∧ Q.coeff (2*q)≠0 := by
  dsimp only
  have half : p=2*(3*a+2)+1:=by omega
  have dg {l : ℕ} : (model (b:ZMod l)).natDegree≤3:=by unfold model;compute_degree
  have ord : ((model (b:ZMod q))^k).coeff (2*k)≠0:=by
    rw [coefficient,if_pos (by omega : 3∣2*k)]
    exact mul_ne_zero (pow_ne_zero _ unit) (choose_unit (by omega) (by omega))
  constructor
  · rw [product_half half hq,polynomial_product half dg,coefficient,if_neg (by omega : ¬3∣2*(3*a+2)),map_zero,zero_mul]
  rw [Nat.mul_comm p q,product_half hq half,polynomial_product hq dg,←ZMod.expand_card]
  have qpos:=(Fact.out : q.Prime).pos
  have early:=first_translation (b:ZMod q) a
  constructor
  · intro j low
    rw [coeff_C_mul,coeff_expand qpos]
    split
    · rename_i div
      have small : j/q<2:=(Nat.div_lt_iff_lt_mul qpos).mpr low
      have options (m : ℕ) (hm : m<2) : m=0 ∨ m=1 := by omega
      rcases options _ small with zero|one
      · rw [zero,early.1,mul_zero]
      · rw [one,early.2.1,mul_zero]
    · rw [mul_zero]
  · rw [coeff_C_mul,coeff_expand_mul qpos]
    exact mul_ne_zero ord (second_nonzero hp split band unit)

end PrimeFactors.CubicHasseSupport
