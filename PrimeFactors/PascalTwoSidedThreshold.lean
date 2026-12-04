import PrimeFactors.NodalPascalSpectrum

/-! The first multiple of a given prime in the falling and rising Pascal
coefficients of a multiple of that prime. -/
namespace PrimeFactors.PascalTwoSidedThreshold

private theorem short_digit {p n j : ℕ} (hp : p.Prime) (short : j < p) :
    p ∣ n.choose j ↔ n % p < j := by
  letI : Fact p.Prime := ⟨hp⟩
  have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := j) (p := p)
  rw [Nat.mod_eq_of_lt short, Nat.div_eq_of_lt short, Nat.choose_zero_right, mul_one] at lucas
  rw [lucas.dvd_iff (dvd_refl p)]
  by_cases hit : n % p < j
  · rw [Nat.choose_eq_zero_of_lt hit]
    exact iff_of_true (dvd_zero _) hit
  · exact iff_of_false (ShortPascalRow.prime_above_row hp (Nat.mod_lt _ hp.pos) (by omega)) hit

/-- In the first p² columns the falling coefficient starts being divisible
at p times the first nonzero quotient digit. Nat.choose is zero beyond its row. -/
theorem minus {p s k : ℕ} (hp : p.Prime) (live : 0 < s % p) (short : k < p^2) :
    p ∣ (p*s-1).choose k ↔ p*(s%p) ≤ k := by
  have digit : k / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using short)
  have hs : 0 < s := lt_of_lt_of_le live (Nat.mod_le _ _)
  have repr := Nat.mod_add_div s p
  have rem : (s-1)%p = s%p-1 := by
    rw [show s-1 = (s%p-1)+p*(s/p) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := Nat.mod_lt s hp.pos; omega)]
  rw [NodalPascalSpectrum.digit hp hs, short_digit hp digit, rem,
    Nat.mul_comm p, ← Nat.le_div_iff_mul_le hp.pos]
  omega

private theorem rising_digit {p s k : ℕ} (hp : p.Prime) :
    p ∣ (p*s+k).choose k ↔ p ∣ (s+k/p).choose (k/p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p*s+k) (k := k) (p := p)
  rw [Nat.mul_add_mod, Nat.mul_add_div hp.pos,
    Nat.choose_self, one_mul] at lucas
  exact lucas.dvd_iff (dvd_refl p)

/-- In the rising coefficient the first p² columns detect exactly when
adding the quotient digit to the scaling residue carries in base p. -/
theorem plus {p s k : ℕ} (hp : p.Prime) (short : k < p^2) :
    p ∣ (p*s+k).choose k ↔ p*(p-s%p) ≤ k := by
  have digit : k/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using short)
  have rem := Nat.mod_lt s hp.pos
  rw [rising_digit hp, short_digit hp digit, Nat.add_mod, Nat.mod_eq_of_lt digit,
    Nat.mul_comm p, ← Nat.le_div_iff_mul_le hp.pos]
  by_cases carry : p ≤ s%p + k/p
  · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Both thresholds lie in the proved range when p divides the row parameter
exactly once. This can be used at either prime of a scaled semiprime. -/
theorem thresholds_lt_square {p s : ℕ} (hp : p.Prime) (live : 0 < s % p) :
    p*(s%p) < p^2 ∧ p*(p-s%p) < p^2 := by
  rw [pow_two]
  exact ⟨Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp.pos) hp.pos,
    Nat.mul_lt_mul_of_pos_left (by have := hp.pos; omega) hp.pos⟩

/-- The first divisible falling coefficient belongs to the finite row
precisely when the quotient has reached p. Otherwise the threshold is
the first zero past the end of the row. -/
theorem minus_in_row {p s : ℕ} (hp : p.Prime) :
    p*(s%p) < p*s ↔ p ≤ s := by
  rw [Nat.mul_lt_mul_left hp.pos]
  by_cases high : p ≤ s
  · exact iff_of_true ((Nat.mod_lt _ hp.pos).trans_le high) high
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A scaling between one and both primes preserves the nonzero quotient
digit at either prime. It suffices here for the scaling to be below p. -/
theorem scale_live {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p ≠ q)
    (ha : 0 < a) (small : a < p) : 0 < (a*q)%p := by
  apply Nat.pos_of_ne_zero
  intro zero
  rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero zero) with h | h
  · exact (Nat.not_dvd_of_pos_of_lt ha small) h
  · exact distinct ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

/-- Reversing the same near equality of multiples gives a strictly earlier
smaller-prime threshold at a scaling no larger than the original one.
Here d is either of the two larger-prime distances. -/
theorem smaller_precedes_larger {p q a d : ℕ} (lt : p < q) (apos : 0 < a) (pos : 0 < d)
    (direction : d = a*p%q ∨ d = q-a*p%q) (early : q*d < p*q) :
    ∃ b, 0 < b ∧ b ≤ a ∧ p*min (b*q%p) (p-b*q%p) < q*d := by
  have ds : d < p := Nat.lt_of_mul_lt_mul_left (by simpa only [Nat.mul_comm p q] using early)
  have ap : a*p < a*q := Nat.mul_lt_mul_of_pos_left lt apos
  have candidate (b : ℕ) (near : b*q+d = a*p ∨ a*p+d = b*q) :
      0 < b ∧ b ≤ a ∧ p*min (b*q%p) (p-b*q%p) < q*d := by
    have bp : 0 < b := by
      by_contra! h
      have bz : b = 0 := by omega
      have := Nat.le_mul_of_pos_left p apos
      subst b
      simp only [zero_mul, zero_add] at near
      omega
    have small : b*q < (a+1)*q := by rw [Nat.add_mul, one_mul]; omega
    have bound := Nat.lt_of_mul_lt_mul_right small
    refine ⟨bp, by omega, lt_of_le_of_lt (Nat.mul_le_mul_left p ?_) (Nat.mul_lt_mul_of_pos_right lt pos)⟩
    rcases near with before | after
    · have h := congrArg (· % p) before
      have short := Nat.mod_lt (b*q) (show 0 < p by omega)
      change (b*q+d)%p = (a*p)%p at h
      rw [Nat.add_mod, Nat.mod_eq_of_lt ds, Nat.mul_mod_left] at h
      by_cases carry : p ≤ b*q%p + d
      · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)] at h
        exact (min_le_right _ _).trans (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · have h := congrArg (· % p) after
      change (a*p+d)%p = (b*q)%p at h
      rw [Nat.add_mod, Nat.mod_eq_of_lt ds, Nat.mul_mod_left, zero_add,
        Nat.mod_eq_of_lt ds] at h
      exact (min_le_left _ _).trans h.ge
  have rep := Nat.mod_add_div (a*p) q
  rw [Nat.mul_comm q] at rep
  rcases direction with hd | hd
  · exact ⟨a*p/q, candidate _ (Or.inl (by omega))⟩
  · refine ⟨a*p/q+1, candidate _ (Or.inr ?_)⟩
    have := Nat.mod_lt (a*p) (show 0 < q by omega)
    rw [Nat.add_mul, one_mul]
    omega

end PrimeFactors.PascalTwoSidedThreshold
