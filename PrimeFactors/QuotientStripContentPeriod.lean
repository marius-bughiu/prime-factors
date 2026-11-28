import PrimeFactors.QuotientStripWeightContent
import Mathlib.Data.Nat.Periodic

/-! # The least period of the exact weight-content decoder

The largest returned scale is s. Seeing it at z=s forces any period T to
be a multiple of s. On z=s*j, the same return value detects exactly the
units modulo r. For squarefree r those units have least positive period r.
The argument allows common prime factors between s and r.
-/

namespace PrimeFactors.QuotientStripContentPeriod

open QuotientStripWeightContent

private theorem maximum_iff {s r z : ℕ} :
    decode s r z = some s ↔ z.gcd (s*r)=s := by
  dsimp only [decode]
  split_ifs with allow
  · simp only [Option.some.injEq]
  · simp only [reduceCtorEq,false_iff]
    intro eq
    exact allow (by rw [eq])

/-- At multiples of s, the largest output detects exactly the units modulo r. -/
theorem maximum_on_multiples {s r j : ℕ} (sp : 0<s) :
    decode s r (s*j)=some s ↔ j.Coprime r := by
  rw [maximum_iff,Nat.gcd_mul_left]
  constructor
  · intro eq
    exact Nat.eq_of_mul_eq_mul_left sp (by simpa using eq : s*j.gcd r=s*1)
  · intro cop
    rw [cop.gcd_eq_one,mul_one]

/-- Any period of the coprimality predicate for a squarefree modulus is a
multiple of that modulus. CRT tests the entire missing part r/gcd(r,t) at once. -/
theorem coprime_period_dvd {r t : ℕ} (free : Squarefree r)
    (period : Function.Periodic (fun j : ℕ => j.Coprime r) t) : r∣t := by
  by_cases tz : t=0
  · simp [tz]
  let d := r/(r.gcd t)
  have cop : d.Coprime t := Nat.coprime_div_gcd_of_squarefree free tz
  obtain ⟨j,zero,one⟩ := Nat.chineseRemainder cop 0 1
  have unit : j.Coprime r := by
    have same : (j.Coprime r) = ((1:ℕ).Coprime r) := calc
      _ = (j%t).Coprime r := (period.map_mod_nat j).symm
      _ = (1%t).Coprime r := congrArg (fun i : ℕ => i.Coprime r) one
      _ = _ := period.map_mod_nat 1
    exact same ▸ Nat.coprime_one_left r
  have dr : d∣r := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have done : d=1 := Nat.dvd_one.mp (unit.gcd_eq_one ▸ Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp zero) dr)
  have factor : d*(r.gcd t)=r := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  rw [done,one_mul] at factor
  exact factor ▸ Nat.gcd_dvd_right r t

/-- Classification of all shifts preserving both the scale and the rejection
output. The period zero is included. -/
theorem period_iff {s r T : ℕ} (sp : 0<s) (free : Squarefree r) :
    (∀ z, decode s r (z+T)=decode s r z) ↔ s*r∣T := by
  constructor
  · intro period
    have start : decode s r s=some s := maximum_iff.mpr (Nat.gcd_eq_left (dvd_mul_right ..))
    have eq := maximum_iff.mp ((period s).trans start)
    have sum := Nat.gcd_dvd_left (s+T) (s*r)
    rw [eq] at sum
    obtain ⟨t,rfl⟩ := (Nat.dvd_add_iff_right (dvd_refl s)).mpr sum
    have rt : r∣t := coprime_period_dvd free (by
      intro j
      apply propext
      change (j+t).Coprime r ↔ j.Coprime r
      rw [← maximum_on_multiples (j:=j+t) sp,← maximum_on_multiples (j:=j) sp,Nat.mul_add,period])
    exact Nat.mul_dvd_mul_left s rt
  · rintro ⟨t,rfl⟩ z
    have eq := same_scale (s:=s) (r:=r) (Nat.add_mul_mod_self_left z (s*r) t)
    simp only [decode,eq]

/-- The table length sr is minimal among all positive periods of this decoder. -/
theorem least_positive {s r : ℕ} (sp : 0<s) (free : Squarefree r) :
    IsLeast {T : ℕ | 0<T ∧ ∀ z, decode s r (z+T)=decode s r z} (s*r) :=
  ⟨⟨Nat.mul_pos sp (Nat.pos_of_ne_zero free.ne_zero),(period_iff sp free).mpr (dvd_refl _)⟩,
    fun _ h => Nat.le_of_dvd h.1 ((period_iff sp free).mp h.2)⟩

end PrimeFactors.QuotientStripContentPeriod
