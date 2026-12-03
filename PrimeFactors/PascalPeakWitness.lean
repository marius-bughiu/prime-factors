import PrimeFactors.NodalPascalLifts
import PrimeFactors.PascalProjection

/-! Farhi's Pascal-row valuation maximum and an attaining column.
For a specified prime p with p^j ≤ N < p^(j+1), the column p^j−1 attains
j−v_p(N) in row N−1. See Bakir Farhi, Proposition 2 and Theorem 1,
https://arxiv.org/abs/0906.2295. At a radix power N the last column also
attains zero. Selecting the column uses p, and computing the full binomial
may require min(p^j−1, N−p^j) direct multiplicative updates. -/
namespace PrimeFactors.PascalPeakWitness

open Finset
open private units_no_carry from PrimeFactors.NodalPascalLifts

private theorem last_digit {N d : ℕ} (pos : 0<N) (cut : d∣N) :
    (N-1)%d=d-1 := by
  obtain ⟨r,rep⟩ := cut
  have ds : 0<d := by by_contra! h; simp [show d=0 by omega] at rep; omega
  have rs : 0<r := by by_contra! h; simp [show r=0 by omega] at rep; omega
  have size := Nat.le_mul_of_pos_right d rs
  have row : N-1=d-1+d*(r-1) := by rw [rep,Nat.mul_sub,Nat.mul_one]; omega
  rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

/-- Kummer permits carries only above the trailing base-p zero digits of N. -/
theorem bound {p N j k : ℕ} [hp : Fact p.Prime] (upper : N<p^(j+1)) (valid : k<N) :
    padicValNat p ((N-1).choose k)≤j-padicValNat p N := by
  have ps := hp.out.pos
  have size : k≤N-1 := by omega
  by_cases small : N=1
  · subst N
    have e : k=0 := by omega
    simp [e]
  have logbound : Nat.log p (N-1)<j+1 :=
    Nat.log_lt_of_lt_pow (by omega) ((Nat.sub_le N 1).trans_lt upper)
  rw [padicValNat_choose size logbound]
  have sub : ((Ico 1 (j+1)).filter fun i => p^i≤k%p^i+(N-1-k)%p^i) ⊆
      Ico (padicValNat p N+1) (j+1) := by
    intro i hi
    obtain ⟨mem,carry⟩ := mem_filter.mp hi
    apply mem_Ico.mpr
    refine ⟨?_,(mem_Ico.mp mem).2⟩
    by_contra! h
    have cut : p^i∣N := (pow_dvd_pow p (by omega : i≤padicValNat p N)).trans pow_padicValNat_dvd
    exact not_le_of_gt (units_no_carry (pow_pos ps i) size (last_digit (by omega) cut)) carry
  simpa only [Nat.card_Ico,Nat.add_sub_add_right] using card_le_card sub

/-- At the column immediately before the leading radix power, the general
bound is attained. The witness depends on the specified prime. -/
theorem witness {p N j : ℕ} [hp : Fact p.Prime] (low : p^j≤N) (high : N<p^(j+1)) :
    padicValNat p ((N-1).choose (p^j-1))=j-padicValNat p N := by
  have pp := pow_pos hp.out.pos j
  have pos := pp.trans_le low
  have below : N/p^j<p := (Nat.div_lt_iff_lt_mul pp).mpr (by simpa [pow_succ,Nat.mul_comm] using high)
  have above : 0<N/p^j := (Nat.div_pos low pp)
  have unit := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt above below)
  have rel := Nat.succ_mul_choose_eq (N-1) (p^j-1)
  simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel pp,Nat.sub_add_cancel pos] at rel
  have v := congrArg (padicValNat p) rel
  rw [padicValNat.mul pos.ne' (Nat.choose_pos (Nat.sub_le_sub_right low 1)).ne',
    padicValNat.mul (Nat.choose_pos low).ne' pp.ne',padicValNat.prime_pow,
    pascal_valuation_power j N low,unit,zero_add] at v
  omega

theorem semiprime {p q j : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (ne : p≠q)
    (low : p^j≤p*q) (high : p*q<p^(j+1)) :
    (p^j-1<p*q ∧ padicValNat p ((p*q-1).choose (p^j-1))=j-1) ∧
      ∀ k<p*q, padicValNat p ((p*q-1).choose k)≤j-1 := by
  have pv : padicValNat p (p*q)=1 := by
    rw [padicValNat.mul hp.out.ne_zero hq.ne_zero,padicValNat_self,
      padicValNat.eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr ne),add_zero]
  have pos := pow_pos hp.out.pos j
  refine ⟨⟨by omega,?_⟩,?_⟩
  · simpa only [pv] using witness low high
  · intro k valid
    simpa only [pv] using bound high valid

/-- The worst p-valuation stays at most one precisely below this threshold. -/
theorem threshold {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (ne : p≠q) :
    (∀ k<p*q, padicValNat p ((p*q-1).choose k)≤1) ↔ q<p^2 := by
  have nn := Nat.mul_ne_zero hp.out.ne_zero hq.ne_zero
  have low := Nat.pow_log_le_self p nn
  have high := Nat.lt_pow_succ_log_self hp.out.one_lt (p*q)
  obtain ⟨⟨idx,reach⟩,limit⟩ := semiprime hq ne low high
  have eqn : p*q<p^3 ↔ q<p^2 := by
    rw [show p^3=p*p^2 by ring,Nat.mul_lt_mul_left hp.out.pos]
  constructor
  · intro h
    have peak := h _ idx
    rw [reach] at peak
    apply eqn.mp
    exact Nat.lt_pow_of_log_lt hp.out.one_lt (by omega)
  · intro h k hk
    have small := Nat.log_lt_of_lt_pow nn (eqn.mpr h)
    exact (limit k hk).trans (by omega)

end PrimeFactors.PascalPeakWitness
