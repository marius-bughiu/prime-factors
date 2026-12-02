import PrimeFactors.OrderDivisorSumBits
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-! A Fermat pass plus a single failed divisor-exponent test supplies a
prime-power divisor of both prime predecessors. These conditions can be tested
using the public product and a partial factorization of its predecessor. -/
namespace PrimeFactors.FermatPassSumLanes

/-- If reducing a known annihilating exponent by one prime fails, the whole
prime part of the annihilator divides the order. The cofactor of `E` can
remain unfactored. -/
theorem witnessed_power {G : Type*} [Monoid G] {u : G} {E r k : ℕ} (prime : r.Prime)
    (power : r^k∣E) (pass : u^E=1) (miss : u^(E/r)≠1) : r^k ∣ orderOf u := by
  obtain ⟨h,hh⟩ := orderOf_dvd_of_pow_eq_one pass
  have cop : r.Coprime h := by
    apply prime.coprime_iff_not_dvd.mpr
    rintro ⟨t,ht⟩
    apply miss
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hh,ht,show orderOf u*(r*t)=r*(orderOf u*t) by ring,Nat.mul_div_cancel_left _ prime.pos]
    exact dvd_mul_right ..
  exact (cop.pow_left k).dvd_of_dvd_mul_right (hh ▸ power)

/-- A witnessed prime power gives one congruence for the sum modulo its
square. The witness invokes only two powers of a public unit. -/
theorem sum_lane {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (u : (ZMod (p*q))ˣ) (prime : r.Prime) (power : r^k∣p*q-1)
    (pass : u^(p*q-1)=1) (miss : u^((p*q-1)/r)≠1) :
    p+q ≡ p*q+1 [MOD (r^k)^2] := by
  have ord := witnessed_power prime power pass miss
  simpa only [Nat.gcd_eq_left power,sq] using OrderDivisorSumBits.of_dvd_exponent
    hp.one_lt hq.one_lt (ord.trans (OrderDivisorSumBits.unit_order_dvd hp hq ne u))

/-- The arithmetic data for a 26-bit balanced base-two strong pseudoprime. -/
theorem classroom_powers :
    (2:ZMod 35851037)^35851036=1 ∧
    (2:ZMod 35851037)^(35851036/2)=-1 ∧
    (2:ZMod 35851037)^(35851036/13)=10577767 ∧
    (2:ZMod 35851037)^(35851036/47)=29133459 := by
  refine ⟨?_,?_,?_,?_⟩ <;> try simp only [Nat.reduceDiv]
  all_goals reduce_mod_char

theorem classroom_gcds :
    Nat.gcd (10577767-1) 35851037=1 ∧ Nat.gcd (29133459-1) 35851037=1 := by decide +kernel

/-- The powers alone restrict the sum to a single residue modulo 373,321.
The assumptions admit the distinct 13-bit primes in `classroom_product`. -/
theorem classroom_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (prod : p*q=35851037) : p+q ≡ 12222 [MOD 373321] := by
  have unit : Nat.Coprime 2 (p*q) := by rw [prod]; decide +kernel
  let u := ZMod.unitOfCoprime 2 unit
  have same (e : ℕ) : u^e=1 ↔ (2:ZMod 35851037)^e=1 := by
    rw [Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val,Units.val_one,u,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
    rw [prod]
  obtain ⟨pass,_,thirteen,fortySeven⟩ := classroom_powers
  have E : p*q-1=35851036 := by rw [prod]
  have pass' : u^(p*q-1)=1 := by rw [E,same]; exact pass
  have get {r : ℕ} (prime : r.Prime) (div : r∣35851036)
      (failed : (2:ZMod 35851037)^(35851036/r)≠1) : p+q ≡ p*q+1 [MOD r^2] := by
    have := sum_lane (k:=1) hp hq ne u prime (by simpa only [pow_one,E] using div)
      pass' (by rw [E]; exact fun eq => failed ((same _).mp eq))
    simpa only [pow_one] using this
  have x := get (r:=13) (by decide) (by decide) (by rw [thirteen]; decide +kernel)
  have y := get (r:=47) (by decide) (by decide) (by rw [fortySeven]; decide +kernel)
  have z := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (13^2) (47^2))).mp ⟨x,y⟩
  rw [prod] at z
  exact z.trans (by decide +kernel)

theorem classroom_product : Nat.Prime 4889 ∧ Nat.Prime 7333 ∧ 4889*7333=35851037 ∧
    2^12 ≤ 4889 ∧ 7333 < 2^13 := by
  exact ⟨by norm_num,by norm_num,by decide,by decide,by decide⟩

end PrimeFactors.FermatPassSumLanes
