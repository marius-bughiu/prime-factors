import PrimeFactors.NodalPascalSpectrum
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! No higher power of the product increases an entry's gcd in row pq−1. -/
namespace PrimeFactors.NodalPascalLifts

open Finset NodalPascalSpectrum

private theorem units_no_carry {n p k : ℕ} (pos : 0<p) (valid : k≤n)
    (last : n%p=p-1) : k%p+(n-k)%p<p := by
  have a := Nat.mod_lt k pos
  have b := Nat.mod_lt (n-k) pos
  have rem : (k%p+(n-k)%p)%p=p-1 := by
    rw [←Nat.add_mod,Nat.add_sub_of_le valid,last]
  by_contra! carry
  rw [Nat.mod_eq_sub_mod carry,Nat.mod_eq_of_lt (by omega)] at rem
  omega

/-- Kummer's possible carry positions are the boundaries p and p².
The former is excluded by the lowest digit of pq−1. -/
theorem valuation_le_one {p q k : ℕ} (hp : p.Prime) (pos : 0<q) (band : q<2*p)
    (valid : k<p*q) : padicValNat p ((p*q-1).choose k)≤1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have ps := hp.pos
  have row : p*q-1=p-1+p*(q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p pos
    omega
  have last : (p*q-1)%p=p-1 := by rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have kn : k≤p*q-1 := by omega
  have no := units_no_carry ps kn last
  have pq := Nat.le_mul_of_pos_right p pos
  have pp := hp.two_le
  have less : p*q-1<p^3 := by
    have low := Nat.mul_lt_mul_of_pos_left band ps
    have high := Nat.mul_le_mul_right (p*p) pp
    nlinarith only [low,high,Nat.sub_le (p*q) 1]
  rw [padicValNat_choose kn (Nat.log_lt_of_lt_pow (by omega) less)]
  have sub : ((Ico 1 3).filter fun i => p^i≤k%p^i+(p*q-1-k)%p^i) ⊆ {2} := by
    intro i hi
    obtain ⟨mem,carry⟩ := mem_filter.mp hi
    have bounds := mem_Ico.mp mem
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · simp only [pow_one] at carry
      omega
    · simp
  simpa only [card_singleton] using card_le_card sub

theorem valuation {p q k : ℕ} (hp : p.Prime) (lt : p<q) (band : q<2*p)
    (valid : k<p*q) :
    padicValNat p ((p*q-1).choose k) = if p*q-p^2≤k ∧ k<p^2 then 1 else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have pos := Nat.choose_pos (show k≤p*q-1 by omega)
  have cut := smaller_interval hp lt band valid
  have bound := valuation_le_one hp (by omega) band valid
  split_ifs with h
  · exact le_antisymm bound (one_le_padicValNat_of_dvd pos (cut.mpr h))
  · exact padicValNat.eq_zero_of_not_dvd (cut.not.mpr h)

/-- Every positive modulus power has exactly the same raw-gcd reading. -/
theorem power_gcd {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (valid : k<p*q) (e : ℕ) :
    ((p*q-1).choose k).gcd ((p*q)^(e+1)) = if p*q-p^2≤k ∧ k<p^2 then p else 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have miss := larger_misses hq hp.pos lt valid
  have cut := smaller_interval hp lt band valid
  have value := valuation hp lt band valid
  have pos := Nat.choose_pos (show k≤p*q-1 by omega)
  split_ifs with h
  · rw [if_pos h] at value
    have flat : ¬p^2∣(p*q-1).choose k := by
      rw [padicValNat_dvd_iff_le pos.ne',value]
      decide
    obtain ⟨v,factor⟩ := cut.mpr h
    have cp : v.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
      intro dv
      exact flat (factor ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left p dv)))).symm
    have cq : v.Coprime q := (hq.coprime_iff_not_dvd.mpr (by
      intro dv
      exact miss (factor ▸ dvd_mul_of_dvd_right dv p))).symm
    have co : v.Coprime ((p*q)^e*q) := ((cp.mul_right cq).pow_right e).mul_right cq
    rw [factor,pow_succ,show (p*q)^e*(p*q)=p*((p*q)^e*q) by ring,
      Nat.gcd_mul_left,co.gcd_eq_one,mul_one]
  · have cp := (hp.coprime_iff_not_dvd.mpr (cut.not.mpr h)).symm
    have cq := (hq.coprime_iff_not_dvd.mpr miss).symm
    exact ((cp.mul_right cq).pow_right (e+1)).gcd_eq_one

end PrimeFactors.NodalPascalLifts
