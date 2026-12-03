import PrimeFactors.VariableLucasRank

/-! A uniform integer height bound for ordinary Lucas terms, including
oscillating recurrences and either sign of the norm. -/
namespace PrimeFactors.VariableLucasGrowth

open CyclotomicPascal VariableLucasRank

private theorem adjacent {P Q : ℤ} {b : ℕ} (pCap : |P|≤(2:ℤ)^b) (qCap : |Q|≤(2:ℤ)^b) (j : ℕ) :
    |lucasU P Q j|≤((2:ℤ)^(b+1))^j ∧ |lucasU P Q (j+1)|≤((2:ℤ)^(b+1))^j := by
  induction j with
  | zero => simp [lucasU]
  | succ j ih =>
    have pos : 0<((2:ℤ)^(b+1))^j := by positivity
    have big : 1≤(2:ℤ)^(b+1) := one_le_pow₀ (by norm_num)
    have old := ih.2
    rw [pow_succ ((2:ℤ)^(b+1))]
    refine ⟨old.trans (le_mul_of_one_le_right pos.le big),?_⟩
    change |P*lucasU P Q (j+1)-Q*lucasU P Q j|≤_
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    have left := mul_le_mul pCap ih.2 (abs_nonneg _) (by positivity)
    have right := mul_le_mul qCap ih.1 (abs_nonneg _) (by positivity)
    calc _ ≤ _ := add_le_add left right
         _ = _ := by rw [pow_succ (2:ℤ) b]; ring

/-- Only the individual parameter heights enter. There is no assumption about
the sign of the discriminant or positivity of the underlying sequence. -/
theorem bound {P Q : ℤ} {b j : ℕ} (pCap : |P|≤(2:ℤ)^b) (qCap : |Q|≤(2:ℤ)^b) (jp : 0<j) :
    term P Q j<2^((b+1)*j) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  have prev := (adjacent pCap qCap i).2
  have large : 1 < (2:ℤ)^(b+1) := one_lt_pow₀ (by norm_num) (by omega)
  have strict : |lucasU P Q (i+1)|<(2:ℤ)^((b+1)*(i+1)) := by
    rw [pow_mul,pow_succ]
    exact prev.trans_lt (lt_mul_of_one_lt_right (by positivity) large)
  dsimp only [term]
  rw [←Int.natCast_natAbs] at strict
  exact_mod_cast strict

end PrimeFactors.VariableLucasGrowth
