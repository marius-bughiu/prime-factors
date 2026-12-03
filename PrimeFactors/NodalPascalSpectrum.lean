import PrimeFactors.ShortPascalRow

/-! The gcd of every entry in Pascal row pq−1, including its middle entry. -/
namespace PrimeFactors.NodalPascalSpectrum

open Finset

def rowGCD (n k : ℕ) := ((n-1).choose k).gcd n

/-- All valid columns whose entries have a nontrivial gcd with the row parameter. -/
noncomputable def hits (n : ℕ) := (range n).filter (fun k => 1<rowGCD n k)

/-- The last digit of pq−1 is p−1, so it never causes a Lucas zero. -/
theorem digit {p q : ℕ} (hp : p.Prime) (pos : 0<q) (k : ℕ) :
    p ∣ (p*q-1).choose k ↔ p ∣ (q-1).choose (k/p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have ps := hp.pos
  have row : p*q-1=p-1+p*(q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p pos
    omega
  have low : (p*q-1)%p=p-1 := by
    rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have high : (p*q-1)/p=q-1 := by
    rw [row,Nat.add_mul_div_left _ _ ps,Nat.div_eq_of_lt (by omega),zero_add]
  have congr := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n:=p*q-1) (k:=k) (p:=p)
  rw [low,high] at congr
  have short := Nat.mod_lt k ps
  have unit := ShortPascalRow.prime_above_row hp (show p-1<p by omega)
    (show k%p≤p-1 by omega)
  rw [congr.dvd_iff (dvd_refl p),hp.dvd_mul,or_iff_right unit]

/-- At the larger prime both surviving digits lie in rows strictly below q. -/
theorem larger_misses {p q k : ℕ} (hq : q.Prime) (pos : 0<p) (lt : p<q)
    (valid : k<p*q) : ¬q ∣ (p*q-1).choose k := by
  rw [mul_comm p q,digit hq pos]
  have short : k/q<p := (Nat.div_lt_iff_lt_mul hq.pos).mpr valid
  exact ShortPascalRow.prime_above_row hq (by omega) (by omega)

/-- At the smaller prime exactly the middle interval of quotient digits hits. -/
theorem smaller_quotient {p q k : ℕ} (hp : p.Prime) (lt : p<q) (band : q<2*p)
    (valid : k<p*q) : p ∣ (p*q-1).choose k ↔ q-p≤k/p ∧ k/p<p := by
  have ps := hp.pos
  have short : k/p<q := (Nat.div_lt_iff_lt_mul ps).mpr (by simpa [Nat.mul_comm] using valid)
  rw [digit hp (by omega),ShortPascalRow.column_iff hp (by omega) (by omega) (by omega)]
  omega

theorem smaller_interval {p q k : ℕ} (hp : p.Prime) (lt : p<q) (band : q<2*p)
    (valid : k<p*q) : p ∣ (p*q-1).choose k ↔ p*q-p^2≤k ∧ k<p^2 := by
  rw [smaller_quotient hp lt band valid,Nat.le_div_iff_mul_le hp.pos,
    Nat.div_lt_iff_lt_mul hp.pos,Nat.sub_mul,Nat.mul_comm q p,pow_two]

/-- Complete classification for the raw integer entries of the row. -/
theorem row {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (valid : k<p*q) :
    rowGCD (p*q) k = if p*q-p^2≤k ∧ k<p^2 then p else 1 := by
  have miss := larger_misses hq hp.pos lt valid
  split_ifs with h
  · exact NormBatchGCD.one_batch hq ((smaller_interval hp lt band valid).mpr h) miss
  · have no := (smaller_interval hp lt band valid).not.mpr h
    exact (Nat.coprime_mul_iff_right.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr no).symm,(hq.coprime_iff_not_dvd.mpr miss).symm⟩).gcd_eq_one

theorem hit_interval {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) : hits (p*q) = Ico (p*q-p^2) (p^2) := by
  ext k
  simp only [hits,mem_filter,mem_range,mem_Ico]
  have high : p^2≤p*q := by simpa [pow_two] using Nat.mul_le_mul_left p lt.le
  by_cases valid : k<p*q
  · rw [and_iff_right valid,row hp hq lt band valid]
    split_ifs with h
    · exact iff_of_true hp.one_lt h
    · exact iff_of_false (lt_irrefl 1) h
  · omega

theorem hit_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) : (hits (p*q)).card = 2*p^2-p*q := by
  rw [hit_interval hp hq lt band,Nat.card_Ico]
  have high : p^2≤p*q := by simpa [pow_two] using Nat.mul_le_mul_left p lt.le
  omega

/-- If the width is supplied, the smaller prime is an exact integer square root. -/
theorem width_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) : ((p*q+(hits (p*q)).card)/2).sqrt=p := by
  have short : p*q<2*p^2 := by
    simpa [Nat.mul_comm,Nat.mul_assoc,pow_two,Nat.mul_left_comm] using
      Nat.mul_lt_mul_of_pos_left band hp.pos
  rw [hit_count hp hq lt band,show (p*q+(2*p^2-p*q))/2=p^2 by omega,Nat.sqrt_eq']

/-- Rounding (N−1)/m down gives a strict ratio condition at the lower endpoint. -/
theorem fraction {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (denom : 2≤m) :
    rowGCD (p*q) ((p*q-1)/m) = if (m-1)*q<m*p then p else 1 := by
  have pos := Nat.mul_pos hp.pos hq.pos
  have short : (p*q-1)/m<p^2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have low := Nat.mul_le_mul_left (p^2) denom
    have high := Nat.mul_lt_mul_of_pos_left band hp.pos
    nlinarith only [low,high,Nat.sub_le (p*q) 1]
  have valid : (p*q-1)/m<p*q := (Nat.div_le_self _ _).trans_lt (by omega)
  have cut : p*q-p^2≤(p*q-1)/m ↔ (m-1)*q<m*p := by
    rw [pow_two,←Nat.mul_sub, Nat.le_div_iff_mul_le (by omega : 0<m),
      Nat.mul_assoc,Nat.mul_comm (q-p) m]
    calc
      p*(m*(q-p))≤p*q-1 ↔ p*(m*(q-p))<p*q := by omega
      _ ↔ m*(q-p)<q := Nat.mul_lt_mul_left hp.pos
      _ ↔ (m-1)*q<m*p := by
        rw [Nat.mul_sub,Nat.sub_mul,Nat.one_mul]
        have := Nat.mul_le_mul_left m lt.le
        have := Nat.le_mul_of_pos_left q (show 0<m by omega)
        omega
  simp only [row hp hq lt band valid,and_iff_left short,cut]

/-- A supplied hit bit at a square column in the upper half compares u with p. -/
theorem square_column {p q u : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (middle : p*q≤2*u^2) (valid : u^2<p*q) :
    1<rowGCD (p*q) (u^2) ↔ u<p := by
  have tight : p*q<2*p^2 := by
    simpa [Nat.mul_comm,Nat.mul_assoc,pow_two,Nat.mul_left_comm] using
      Nat.mul_lt_mul_of_pos_left band hp.pos
  have lower : p*q-p^2≤u^2 := by omega
  rw [row hp hq lt band valid]
  simp only [lower,true_and,Nat.pow_lt_pow_iff_left (by decide : 2≠0)]
  split_ifs with h
  · exact iff_of_true hp.one_lt h
  · exact iff_of_false (lt_irrefl 1) h

end PrimeFactors.NodalPascalSpectrum
