import PrimeFactors.CubicHassePairedTwistsGap

/-! The first possible failure in absolute factor gap of the fixed negative
twist, among mixed products in the balanced band. -/
namespace PrimeFactors.CubicHassePairedTwistsGapControl
open CubicHassePairedTwistsGap CubicHasseCoefficient CubicHasseSextic

private def W : ℕ := 3*5*7*11*13*17*19*23*239*177019*6983*5015117*1830839

private theorem factors : ∀ i : Fin 13, i.val%3≠0 → (U i).natAbs∣W^16 := by decide +kernel

/-- Only four split primes need further consideration at these offsets. -/
private theorem short_list {q i : ℕ} (qp : q.Prime) (split : q%3=1) (le : i≤12) (eligible : i%3≠0)
    (div : (q:ℤ)∣U i) : q=7 ∨ q=13 ∨ q=19 ∨ q=177019 := by
  have d : q∣(U i).natAbs:=(Int.natAbs_dvd_natAbs.mpr div)
  have w:=qp.dvd_of_dvd_pow (d.trans (factors ⟨i,by omega⟩ eligible))
  simp only [W,qp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 239),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 177019),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 6983),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 5015117),
    Nat.prime_dvd_prime_iff_eq qp (by norm_num1 : Nat.Prime 1830839)] at w
  omega

theorem guaranteed {p q s h i : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=2*s+1) (hq : q=2*h+1)
    (inert : p%3=2) (split : q%3=1) (fit : i≤h) (gap : s=h+i ∨ s+i=h) (le : i≤12) :
    (p*q).gcd (reading (model (-1:ℤ)) (p*q) 1).natAbs=p := by
  apply (reading_iff hp hq inert split fit gap).mpr
  intro div
  have eligible : i%3≠0:=by omega
  have ql:=short_list (Fact.out : q.Prime) split le eligible div
  have forbid : p≠177005:=by rintro rfl;have := (Fact.out : Nat.Prime 177005);norm_num1 at this
  rcases ql with rfl|rfl|rfl|rfl <;> interval_cases i <;>
    first | omega | norm_num [U,CubicHasseWindowProduct.cleared] at div

private instance prime3797 : Fact (Nat.Prime 3797):=⟨by norm_num1⟩
private instance prime3823 : Fact (Nat.Prime 3823):=⟨by norm_num1⟩

theorem first_gap_failure : ¬(3797*3823).gcd (reading (model (-1:ℤ)) (3797*3823) 1).natAbs=3797 := by
  rw [reading_iff (s:=1898) (h:=1911) (i:=13) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  push_neg
  decide +kernel

end PrimeFactors.CubicHassePairedTwistsGapControl
