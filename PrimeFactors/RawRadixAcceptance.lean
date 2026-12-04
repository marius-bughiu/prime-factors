import PrimeFactors.RadixDiscriminantRemainder
import PrimeFactors.GuardedRadixPopulation

/-! The integer square root of an inexact nonnegative discriminant cannot
produce an extra factor as large as the radix. -/
namespace PrimeFactors.RawRadixAcceptance

open CarryFreeRadixProduct GuardedRadixPopulation

set_option exponentiation.threshold 4096

theorem digits (B n : ℕ) :
    n = high B n*B^2 + middle B n*B + low B n := by
  have whole : B*(B*high B n+middle B n)+low B n=n := by
    rw [high,middle,low,pow_two,←Nat.div_div_eq_div_mul,Nat.div_add_mod,Nat.div_add_mod]
  exact whole.symm.trans (by ring)

theorem low_positive {n k : ℕ} (odd : Odd n) (kp : 0<k) : 0<low (2^k) n := by
  by_contra! h
  have div : 2^k∣n := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
  have both := (dvd_pow_self 2 kp.ne').trans div
  have := Nat.mod_eq_zero_of_dvd both
  have := Nat.odd_iff.mp odd
  omega

/-- At nonnegative discriminant, the raw and guarded readers succeed on
exactly the same seeds when both possible factors are at least the radix. -/
theorem nonnegative_iff {p q B : ℕ} (bp : 0<B) (left : B≤p) (right : B≤q)
    (ap : 0<high B (p*q)) (cp : 0<low B (p*q))
    (nonneg : 4*high B (p*q)*low B (p*q)≤(middle B (p*q))^2) :
    (readout B (p*q)=p ∨ readout B (p*q)=q) ↔
      guardedRead B (p*q)=some p ∨ guardedRead B (p*q)=some q := by
  let n := p*q
  have forced {f : ℕ} (big : B≤f) (hit : readout B n=f) : Guard B n := by
    have dn := Nat.gcd_dvd_left n (high B n*B+cross B n)
    have dt := Nat.gcd_dvd_right n (high B n*B+cross B n)
    change readout B n ∣ n at dn
    change readout B n ∣ high B n*B+cross B n at dt
    rw [hit] at dn dt
    exact ⟨ap,cp,nonneg,RadixDiscriminantRemainder.square_of_common_divisor ap cp nonneg
      (Nat.mod_lt _ bp) big (digits B n) dn dt⟩
  change (readout B n=p ∨ readout B n=q) ↔ guardedRead B n=some p ∨ guardedRead B n=some q
  constructor
  · intro hit
    have pass := hit.elim (forced left) (forced right)
    simpa only [guardedRead,if_pos pass,Option.some.injEq] using hit
  · by_cases pass : Guard B n
    · simpa only [guardedRead,if_pos pass,Option.some.injEq] using
        (fun h : readout B n=p ∨ readout B n=q => h)
    · simp [guardedRead,pass]

/-- At a radix above both factors the candidate is the ordinary quotient.
A positive quotient is smaller than either prime; a zero quotient gives the
whole modulus. This covers all larger binary widths of a balanced input. -/
theorem wide {p q B : ℕ} (pl : 1<p) (ql : 1<q) (pb : p<B) (qb : q<B) :
    readout B (p*q)≠p ∧ readout B (p*q)≠q := by
  have bp : 0<B := by omega
  have halfP : p*q/B<p := (Nat.div_lt_iff_lt_mul bp).mpr (Nat.mul_lt_mul_of_pos_left qb (by omega))
  have halfQ : p*q/B<q := (Nat.div_lt_iff_lt_mul bp).mpr (by
    rw [Nat.mul_comm p q]; exact Nat.mul_lt_mul_of_pos_left pb (by omega))
  have highZero : high B (p*q)=0 := Nat.div_eq_of_lt (by
    rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le pb qb.le (by omega))
  have mid : middle B (p*q)=p*q/B := Nat.mod_eq_of_lt (halfP.trans pb)
  have cand : high B (p*q)*B+cross B (p*q)=p*q/B := by
    simp only [cross,highZero,mid,Nat.mul_zero,zero_mul,Nat.sub_zero,Nat.sqrt_eq',zero_add]
    omega
  rw [readout,cand]
  by_cases zero : p*q/B=0
  · rw [zero,Nat.gcd_zero_right]
    exact ⟨(lt_mul_of_one_lt_right (by omega) ql).ne',
      (lt_mul_of_one_lt_left (by omega) pl).ne'⟩
  · have le := Nat.le_of_dvd (Nat.pos_of_ne_zero zero) (Nat.gcd_dvd_right (p*q) (p*q/B))
    exact ⟨(le.trans_lt halfP).ne,(le.trans_lt halfQ).ne⟩

end PrimeFactors.RawRadixAcceptance
