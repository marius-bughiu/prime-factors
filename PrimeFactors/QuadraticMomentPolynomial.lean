import PrimeFactors.QuadraticEvenMomentCongruences

/-! # Applying an integer polynomial to a sequence of quadratic readings

A shift of the even order by two multiplies a residue contribution by
its square. Thus any integer combination of shifted readings has a
single congruence obtained by evaluating its polynomial at those squares. -/

namespace PrimeFactors.QuadraticMomentPolynomial

open Finset NegativeEightTamePair PeriodicMomentRows PeriodicMomentCongruence
open QuadraticEvenMomentCongruences
open scoped Polynomial

noncomputable section

/-- Apply the coefficients to successive indices of a sequence. -/
noncomputable def shifted (P : Polynomial ℤ) (F : ℕ → ℚ) (v : ℕ) : ℚ :=
  ∑ i∈P.support, (P.coeff i:ℚ)*F (v+i)

/-- Even-order sequence on a native period. -/
noncomputable def values (b N : ℕ) (c : ℕ → ℤ) (v : ℕ) := reading (b*N) (twist N c) (2*v)

noncomputable def weighted (P : Polynomial ℤ) (U v : ℕ) (c w : ℕ → ℤ) : ℤ :=
  ∑ j∈range U, c j*w j*(j:ℤ)^(2*v)*P.eval ((j:ℤ)^2)

private theorem expand (P : Polynomial ℤ) (U v : ℕ) (c w : ℕ → ℤ) :
    weighted P U v c w =
      ∑ i∈P.support, P.coeff i* ∑ j∈range U,c j*w j*(j:ℤ)^(2*(v+i)) := by
  unfold weighted
  simp_rw [Polynomial.eval_eq_sum,Polynomial.sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_add,pow_add,pow_mul]
  ring

private theorem native_row {N b k : ℕ} {c : ℕ → ℤ} (bp : 0<b)
    (odd : Odd N) (ns : ¬IsSquare N) (hp : Function.Periodic c b) (div : b∣2^k) (m : ℕ) :
    (N:ℚ)*reading (b*N) (twist N c) m+
      ((∑ j∈range (2^k),c j*weightAt (2^k) N j*(j:ℤ)^m : ℤ):ℚ)∈multiples k := by
  obtain ⟨r,eq⟩ := div
  have rp : 0<r := Nat.pos_of_mul_pos_left (eq ▸ pow_pos (by decide : 0<2) k)
  have hpU : Function.Periodic c (2^k) := by rw [eq,Nat.mul_comm]; simpa using hp.nat_mul r
  have transfer := tame_row odd ns hpU m
  have same : reading (2^k*N) (twist N c) m=reading (b*N) (twist N c) m := by
    rw [eq,show b*r*N=r*(b*N) by ring]
    unfold reading
    rw [BernoulliPeriodRefinement.refine (Nat.mul_pos bp odd.pos) rp (twist_period N b c hp)]
  rwa [same] at transfer

/-- All polynomial combinations use the same residue weights, including
when their coefficients have opposite signs. -/
theorem polynomial_row {N b k : ℕ} {c : ℕ → ℤ} (bp : 0<b)
    (odd : Odd N) (ns : ¬IsSquare N) (hp : Function.Periodic c b) (div : b∣2^k)
    (P : Polynomial ℤ) (v : ℕ) :
    (N:ℚ)*shifted P (values b N c) v+
      (weighted P (2^k) v c (weightAt (2^k) N):ℚ) ∈ multiples k := by
  have member (i : ℕ) :
      (P.coeff i:ℚ)*((N:ℚ)*values b N c (v+i) +
        ((∑ j∈range (2^k),c j*weightAt (2^k) N j*(j:ℤ)^(2*(v+i)) : ℤ):ℚ)) ∈ multiples k := by
    simpa only [zsmul_eq_mul] using (multiples k).zsmul_mem
      (native_row bp odd ns hp div (2*(v+i))) (P.coeff i)
  rw [shifted,expand,mul_sum]
  push_cast
  rw [←sum_add_distrib]
  apply (multiples k).sum_mem
  intro i _
  have h := member i
  push_cast at h
  convert h using 1
  ring

private theorem p4 : Function.Periodic c4 4 := by
  intro a
  exact congrArg ZMod.χ₄ ((ZMod.natCast_eq_natCast_iff ..).mpr (by simp [Nat.ModEq]))

theorem branches {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (prec : 3≤k)
    (P : Polynomial ℤ) (v : ℕ) :
    let w:=weightAt (2^k) N
    (N:ℚ)*shifted P (values 4 N c4) v+(weighted P (2^k) v c4 w:ℚ)∈multiples k ∧
    (N:ℚ)*shifted P (values 8 N c8) v+(weighted P (2^k) v c8 w:ℚ)∈multiples k := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have div : 8∣2^k := by
    exact (show 2^3∣2^k from pow_dvd_pow 2 prec)
  exact ⟨polynomial_row (by decide) odd ns p4 (dvd_trans (by decide : 4∣8) div) P v,
    polynomial_row (by decide) odd ns (dyadic_period (U:=8) (dvd_refl _)).2 div P v⟩

theorem shifted_add (P : Polynomial ℤ) (F G : ℕ → ℚ) (v : ℕ) :
    shifted P (F+G) v = shifted P F v + shifted P G v := by
  simp only [shifted,Pi.add_apply,mul_add,sum_add_distrib]

theorem shifted_sub (P : Polynomial ℤ) (F G : ℕ → ℚ) (v : ℕ) :
    shifted P (F-G) v = shifted P F v - shifted P G v := by
  simp only [shifted,Pi.sub_apply,mul_sub,sum_sub_distrib]

/-- A monic recurrence may use different polynomials on the sum and
difference of the two characters. -/
theorem masks {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (prec : 3≤k)
    (P : Polynomial ℤ) (v : ℕ) :
    let w:=weightAt (2^k) N
    let F:=values 4 N c4
    let G:=values 8 N c8
    (N:ℚ)*shifted P (F+G) v+(weighted P (2^k) v (c4+c8) w:ℚ)∈multiples k ∧
    (N:ℚ)*shifted P (F-G) v+(weighted P (2^k) v (c4-c8) w:ℚ)∈multiples k := by
  obtain ⟨four,eight⟩ := branches one ns prec P v
  dsimp only
  constructor
  · rw [shifted_add]
    have sum : weighted P (2^k) v (c4+c8) (weightAt (2^k) N) =
        weighted P (2^k) v c4 (weightAt (2^k) N) + weighted P (2^k) v c8 (weightAt (2^k) N) := by
      simp only [weighted,Pi.add_apply,add_mul,sum_add_distrib]
    rw [sum,Int.cast_add]
    convert (multiples k).add_mem four eight using 1
    ring
  · rw [shifted_sub]
    have sub : weighted P (2^k) v (c4-c8) (weightAt (2^k) N) =
        weighted P (2^k) v c4 (weightAt (2^k) N) - weighted P (2^k) v c8 (weightAt (2^k) N) := by
      simp only [weighted,Pi.sub_apply,sub_mul,sum_sub_distrib]
    rw [sub,Int.cast_sub]
    convert (multiples k).sub_mem four eight using 1
    ring

end

end PrimeFactors.QuadraticMomentPolynomial
