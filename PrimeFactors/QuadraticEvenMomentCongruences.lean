import PrimeFactors.PeriodicMomentRows
import PrimeFactors.EvenMomentPairBounds
import PrimeFactors.BernoulliPeriodRefinement

/-! # Correlations between all even orders of two finite quadratic readings

Both quadratic twists use a single tame weight on every dyadic row.
Reflection and the extra vanishing of the sum of the two dyadic signs
raise the divisibility of even-order differences. -/

namespace PrimeFactors.QuadraticEvenMomentCongruences

open Finset PeriodicMomentRows PeriodicMomentCongruence NegativeEightTamePair

private theorem constant_on_rows {U : ℕ} {c : ℕ → ℤ} (hp : Function.Periodic c U) (j t : ℕ) :
    c (j+U*t)=c j := by simpa [Nat.mul_comm] using hp.nat_mul t j

/-- One tame row list works for both dyadic twists and every order at the
chosen precision. The class-number interpretation is unnecessary. -/
theorem tame_row {n k : ℕ} {c : ℕ → ℤ} (odd : Odd n) (ns : ¬IsSquare n)
    (hp : Function.Periodic c (2^k)) (m : ℕ) :
    (n:ℚ)*reading (2^k*n) (twist n c) m +
      ((∑ j∈range (2^k), c j*weightAt (2^k) n j*(j:ℤ)^m : ℤ):ℚ) ∈ multiples k := by
  let U:=2^k
  have cop : n.Coprime U := (Nat.coprime_two_right.mpr odd).pow_right k
  have cancel (j : ℕ) (_ : j<U) : ∑ t∈range n, twist n c (j+U*t)=0 := by
    simp only [twist,constant_on_rows hp,←mul_sum,progression_zero_of_coprime cop odd ns,mul_zero,U]
  have weight (j : ℕ) : rowWeight (twist n c) n U j = c j*weightAt U n j := by
    unfold rowWeight weightAt twist
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [show c (j+U*t)=c j from constant_on_rows hp j t]
    ring
  dsimp only [U] at weight
  simpa only [weight] using reading_row odd cancel m

private theorem subtraction {n k : ℕ} {c : ℕ → ℤ} (odd : Odd n) (ns : ¬IsSquare n)
    (hp : Function.Periodic c (2^k)) (u v : ℕ) :
    (n:ℚ)*(reading (2^k*n) (twist n c) u - reading (2^k*n) (twist n c) v) +
      (EvenMomentPairBounds.menu (2^k) u v c (weightAt (2^k) n):ℚ) ∈ multiples k := by
  let U:=2^k
  have unfoldMenu :
      EvenMomentPairBounds.menu U u v c (weightAt U n) =
      (∑ j∈range U, c j*weightAt U n j*(j:ℤ)^u) -
      ∑ j∈range U, c j*weightAt U n j*(j:ℤ)^v := by
    simp only [EvenMomentPairBounds.menu,mul_sub,sum_sub_distrib]
  have h := (multiples k).sub_mem (tame_row odd ns hp u) (tame_row odd ns hp v)
  rw [unfoldMenu]
  push_cast at h ⊢
  convert h using 1
  ring

theorem remove_menu {N k l : ℕ} {x : ℚ} {M : ℤ} (odd : Odd N) (le : l≤k)
    (h : (N:ℚ)*x+(M:ℚ)∈multiples k) (div : (2:ℤ)^l∣M) : x∈multiples l := by
  apply cancel_odd (by exact_mod_cast odd : Odd (N:ℤ))
  simpa only [Int.cast_natCast,add_sub_cancel_right] using
    (multiples l).sub_mem (lower le h) (of_dvd div)

theorem dyadic_period {U : ℕ} (eight : 8∣U) :
    Function.Periodic c4 U ∧ Function.Periodic c8 U := by
  have four : 4∣U := dvd_trans (by decide : 4∣8) eight
  constructor
  · intro j
    exact congrArg ZMod.χ₄ ((ZMod.natCast_eq_natCast_iff ..).mpr
      (by simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr four).add_left j))
  · intro j
    exact congrArg ZMod.χ₈' ((ZMod.natCast_eq_natCast_iff ..).mpr
      (by simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr eight).add_left j))

/-- On the shared period, two negative even orders separated by a multiple of
2^s agree modulo 2^(s+3) on either branch and modulo 2^(s+5) in their sum. -/
theorem common {N s u v h : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (pos : 0<s)
    (ve : Even v) (step : u=v+2^s*h) :
    let D:=2^(s+5)*N
    let x:=reading D (twist N c4) u-reading D (twist N c4) v
    let y:=reading D (twist N c8) u-reading D (twist N c8) v
    x∈multiples (s+3) ∧ y∈multiples (s+3) ∧ x+y∈multiples (s+5) := by
  let U:=2^(s+5)
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have cop : N.Coprime U := (Nat.coprime_two_right.mpr odd).pow_right _
  have periods := dyadic_period (U:=U) (by exact ⟨2^(s+2), by dsimp [U]; ring⟩)
  have h4 := subtraction odd ns periods.1 u v
  have h8 := subtraction odd ns periods.2 u v
  obtain ⟨m4,m8,mSum⟩ := EvenMomentPairBounds.menu_bounds pos ve step (weightAt U N)
    (fun _ lt _ => weightAt_neg cop one ns lt.le)
  dsimp only
  refine ⟨remove_menu odd (by omega) h4 m4,remove_menu odd (by omega) h8 m8,?_⟩
  apply remove_menu odd (le_refl _) _ mSum
  convert (multiples (s+5)).add_mem h4 h8 using 1
  push_cast
  ring

theorem twist_period (N b : ℕ) (c : ℕ → ℤ) (p : Function.Periodic c b) :
    Function.Periodic (twist N c) (b*N) := by
  intro a
  have h : c (a+b*N)=c a := constant_on_rows p a N
  have same : a+b*N≡a [MOD N] := by simp [Nat.ModEq]
  change c (a+b*N)*jacobiSym (a+b*N:ℕ) N=c a*jacobiSym a N
  rw [h,jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr same)]

/-- The same correlations on the two original periods. N may be nonsquare
and imprimitive. Interpreting a finite reading as an L-value uses the
classical negative-integer identity at the matching character. -/
theorem native {N s u v h : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (pos : 0<s)
    (ve : Even v) (step : u=v+2^s*h) :
    let x:=reading (4*N) (twist N c4) u-reading (4*N) (twist N c4) v
    let y:=reading (8*N) (twist N c8) u-reading (8*N) (twist N c8) v
    x∈multiples (s+3) ∧ y∈multiples (s+3) ∧ x+y∈multiples (s+5) := by
  have npos : 0<N := by omega
  have p4 : Function.Periodic c4 4 := by
    intro a
    exact congrArg ZMod.χ₄ ((ZMod.natCast_eq_natCast_iff ..).mpr (by simp [Nat.ModEq]))
  have fp := twist_period N 4 c4 p4
  have ep := twist_period N 8 c8 (dyadic_period (U:=8) (dvd_refl _)).2
  have four (m : ℕ) : reading (2^(s+5)*N) (twist N c4) m=reading (4*N) (twist N c4) m := by
    rw [show 2^(s+5)*N=2^(s+3)*(4*N) by ring]
    unfold reading
    rw [BernoulliPeriodRefinement.refine (by positivity) (by positivity) fp]
  have eight (m : ℕ) : reading (2^(s+5)*N) (twist N c8) m=reading (8*N) (twist N c8) m := by
    rw [show 2^(s+5)*N=2^(s+2)*(8*N) by ring]
    unfold reading
    rw [BernoulliPeriodRefinement.refine (by positivity) (by positivity) ep]
  simpa only [four,eight] using common one ns pos ve step

end PrimeFactors.QuadraticEvenMomentCongruences
