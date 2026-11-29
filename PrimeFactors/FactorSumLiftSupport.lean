import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Exact support of factor sums in a fixed residue branch

Fix the two factor residues p and q modulo m and the product pq modulo m².
When p is coprime to m, the sums of compatible integer lifts form precisely
one progression with step m gcd(m,q−p). Every integer in the progression
is the exact sum of a pair of signed lifts. The lifted product is fixed only
modulo m². Primality, positivity and an exact product would impose more
conditions.
-/

namespace PrimeFactors.FactorSumLiftSupport

/-- The two lifted residues, their product residue and the exact prescribed sum. -/
def Attainable (m p q S : ℤ) : Prop :=
  ∃ x y : ℤ, x ≡ p [ZMOD m] ∧ y ≡ q [ZMOD m] ∧
    x*y ≡ p*q [ZMOD m^2] ∧ x+y=S

private theorem product_step {m p q e u : ℤ} (nz : m≠0) :
    (p+m*u)*(q+m*(e-u)) ≡ p*q [ZMOD m^2] ↔ m ∣ p*e+(q-p)*u := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨t-u*(e-u),mul_left_cancel₀ nz ?_⟩
    linear_combination ht
  · rintro ⟨t,ht⟩
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    exact ⟨t+u*(e-u),by linear_combination m*ht⟩

private theorem solve_step (m p q e : ℤ) :
    (∃ u : ℤ, m ∣ p*e+(q-p)*u) ↔ (Int.gcd m (q-p):ℤ) ∣ p*e := by
  let g : ℤ := Int.gcd m (q-p)
  constructor
  · rintro ⟨u,sol⟩
    have term : g ∣ (q-p)*u := dvd_mul_of_dvd_left Int.gcd_dvd_right _
    have total : g ∣ p*e+(q-p)*u := Int.gcd_dvd_left.trans sol
    simpa only [add_sub_cancel_right] using dvd_sub total term
  · rintro ⟨k,hk⟩
    refine ⟨-Int.gcdB m (q-p)*k,Int.gcdA m (q-p)*k,?_⟩
    rw [hk,Int.gcd_eq_gcd_ab m (q-p)]
    ring

/-- Before cancelling any units, the exact obstruction to offset m·e is the
divisibility of p·e by gcd(m,q−p). -/
theorem offset {m p q e : ℤ} (nz : m≠0) :
    Attainable m p q (p+q+m*e) ↔ (Int.gcd m (q-p):ℤ) ∣ p*e := by
  rw [←solve_step]
  constructor
  · rintro ⟨x,y,hx,_,prod,total⟩
    obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hx.symm
    have repr : x=p+m*u := by omega
    have partner : y=q+m*(e-u) := by rw [repr] at total; linarith only [total]
    exact ⟨u,(product_step nz).mp (repr ▸ partner ▸ prod)⟩
  · rintro ⟨u,hu⟩
    refine ⟨p+m*u,q+m*(e-u),?_,?_,(product_step nz).mpr hu,by ring⟩
    · exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨u,by ring⟩)
    · exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨e-u,by ring⟩)

/-- All sums in this progression are realized exactly. The modulus m may
have repeated prime factors. Only p must be a unit modulo m. -/
theorem exact_sum {m p q S : ℤ} (pos : 0<m) (unit : IsCoprime p m) :
    Attainable m p q S ↔ S ≡ p+q [ZMOD m*(Int.gcd m (q-p):ℤ)] := by
  let g : ℤ := Int.gcd m (q-p)
  have cop : IsCoprime g p := unit.symm.of_isCoprime_of_dvd_left Int.gcd_dvd_left
  constructor
  · intro lift
    obtain ⟨x,y,hx,hy,prod,total⟩ := lift
    have base := hx.add hy
    rw [total] at base
    obtain ⟨e,he⟩ := Int.modEq_iff_dvd.mp base.symm
    have sum : S=p+q+m*e := by omega
    have div : g∣p*e := (offset pos.ne').mp ⟨x,y,hx,hy,prod,total.trans sum⟩
    obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_left div
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨k,by rw [he,hk]; ring⟩)
  · intro h
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h.symm
    have repr : S=p+q+m*(g*k) := by dsimp only [g]; linear_combination hk
    rw [repr,offset pos.ne']
    exact ⟨p*k,by dsimp only [g]; ring⟩

/-- The same support classification holds if the requested sum is given only
modulo m². The constructive reverse direction already gives exact equality. -/
theorem residue_sum {m p q S : ℤ} (pos : 0<m) (unit : IsCoprime p m) :
    (∃ x y : ℤ, x ≡ p [ZMOD m] ∧ y ≡ q [ZMOD m] ∧ x*y ≡ p*q [ZMOD m^2] ∧
      x+y ≡ S [ZMOD m^2]) ↔ S ≡ p+q [ZMOD m*(Int.gcd m (q-p):ℤ)] := by
  constructor
  · rintro ⟨x,y,hx,hy,prod,total⟩
    have coarse : m*(Int.gcd m (q-p):ℤ) ∣ m^2 := by
      rw [pow_two]
      exact mul_dvd_mul_left m Int.gcd_dvd_left
    exact (total.symm.of_dvd coarse).trans ((exact_sum pos unit).mp ⟨x,y,hx,hy,prod,rfl⟩)
  · intro h
    obtain ⟨x,y,hx,hy,prod,sum⟩ := (exact_sum pos unit).mpr h
    exact ⟨x,y,hx,hy,prod,sum ▸ Int.ModEq.refl _⟩

/-- A modulus forces the base sum on all compatible lifts exactly when it
divides the progression step. One lift at distance one step suffices to test it. -/
theorem forced_modulus {m p q k : ℤ} (pos : 0<m) (unit : IsCoprime p m) :
    (∀ S, Attainable m p q S → S ≡ p+q [ZMOD k]) ↔ k ∣ m*(Int.gcd m (q-p):ℤ) := by
  let step := m*(Int.gcd m (q-p):ℤ)
  constructor
  · intro force
    have lift : Attainable m p q (p+q+step) :=
      (exact_sum pos unit).mpr (Int.add_modEq_right ..)
    have h := Int.modEq_iff_dvd.mp (force _ lift).symm
    simpa only [add_sub_cancel_left] using h
  · intro divides S lift
    exact ((exact_sum pos unit).mp lift).of_dvd divides

/-- For m=12 and residues 5,13, the step is 48. The sums 18,66 and 114
all occur modulo 144. Adding only 12 to the base sum is impossible. -/
theorem controls :
    Attainable 12 5 13 18 ∧ Attainable 12 5 13 66 ∧ Attainable 12 5 13 114 ∧
    ¬ Attainable 12 5 13 30 := by
  have unit : IsCoprime (5:ℤ) 12 := ⟨5,-2,by decide⟩
  simp only [exact_sum (by decide : (0:ℤ)<12) unit]
  decide +kernel

end PrimeFactors.FactorSumLiftSupport
