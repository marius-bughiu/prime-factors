import PrimeFactors.CubicHasseNodalDegree

/-! Gcd of the last difference and a concrete, public-index example. -/
namespace PrimeFactors.CubicHasseNodalDegree
open CubicHasseCoefficient
private theorem rule {p q g : ℕ} (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p)
    (value : g=(if smaller p q<order p q then p else 1)*
      (if larger p q<order p q then q else 1)) :
    (g=p ∨ g=q) ∨ (g=1 ∧ p=2*order p q+1 ∧ 2*q=3*p+1) := by
  rcases lt_trichotomy (smaller p q) (larger p q) with h|h|h
  · have mx : order p q=larger p q := max_eq_right h.le
    left;left
    simpa only [mx,if_pos h,lt_self_iff_false,if_false,mul_one] using value
  · have mx : order p q=larger p q := max_eq_right h.le
    have eq:=(tie po qo lt band).mp h
    obtain ⟨s,hs⟩:=po
    obtain ⟨t,ht⟩:=qo
    right
    refine ⟨?_,?_,eq⟩
    · simpa only [mx,h,lt_self_iff_false,if_false,mul_one] using value
    · unfold order smaller larger
      omega
  · have mx : order p q=smaller p q := max_eq_left h.le
    left;right
    simpa only [mx,if_pos h,lt_self_iff_false,if_false,one_mul] using value

private theorem finite_weight (a b p : ℕ) :
    (if (a:WithBot ℕ)<(b:WithBot ℕ) then p else 1)=(if a<b then p else 1) := by
  by_cases h : a<b
  · rw [if_pos h]
    exact if_pos (show (a:WithBot ℕ)<(b:WithBot ℕ) from WithBot.coe_lt_coe.mpr h)
  · rw [if_neg h]
    exact if_neg (show ¬(a:WithBot ℕ)<(b:WithBot ℕ) from fun cmp=>h (WithBot.coe_lt_coe.mp cmp))

/-- The terminal difference supplies the lower-degree prime in every unequal
case. An equal-degree pair gives gcd one and has the explicit smaller prime 2D+1. -/
theorem terminal {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (lt : p<q) (band : q<2*p) (c : ℤ) :
    let d:=order p q
    let g:=(p*q).gcd (((fwdDiff (1:ℤ))^[d] (reading (model ℤ) (p*q)) c).natAbs)
    (g=p ∨ g=q) ∨ (g=1 ∧ p=2*d+1 ∧ 2*q=3*p+1) := by
  dsimp only
  apply rule po qo lt band
  obtain ⟨le,ri⟩:=local_orders po qo lt band
  have terminal:=CubicHasseGeneralPeak.terminal_gcd po qo lt.ne (by omega) band
    (model ℤ) (by unfold model;compute_degree) c (exact_order po qo lt band c).le
  simpa only [le,ri,finite_weight] using terminal

/-- Numerical data for the weighted branch, without reducing the symbolic
measurement at a literal input. The public-order theorem then applies. -/
theorem selected : 1961=37*53 ∧ Nat.Prime 37 ∧ Nat.Prime 53 ∧ order 37 53=21 ∧
    2*21+1=43 ∧ 127^2=21^2+8*1961 ∧ (127+21)/4=37 := by decide

end PrimeFactors.CubicHasseNodalDegree
