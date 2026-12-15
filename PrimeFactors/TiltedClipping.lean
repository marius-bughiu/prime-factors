import PrimeFactors.TiltedPrefix

/-! Charge the six largest possible auxiliary primes at 128 in the
interpolated term. When too few are omitted, pay a fixed area surcharge. -/
namespace PrimeFactors.TiltedClipping

/-- At most seven minus s clipped factors can precede or equal the
crossing factor, including that factor itself. Use the same loss
bound for the 307 and 311 cutoffs. -/
noncomputable def loss (s : ℕ) : ℚ := (312/128 : ℚ)^(7-s)

theorem lost_factors {s h : ℕ} (limit : h ≤ 6) (suffix : h + (s-1) ≤ 6 ∨ h = 0)
    {A B : ℚ} (bp : 0 ≤ B) (bound : A ≤ B*(312/128)^h) : A ≤ B*loss s := by
  have hh : h ≤ 7-s := by omega
  exact bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 312/128) hh) bp)

private theorem discount (s : ℕ) (large : 4 ≤ s) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ (1-r)*2^s*2 ≤ 16 ∧ r^7*loss s ≤ 1 := by
  by_cases small : s ≤ 6
  · refine ⟨1-8/(2:ℚ)^s,?_⟩
    interval_cases s <;> norm_num [loss]
  · refine ⟨1,?_⟩
    rw [loss, Nat.sub_eq_zero_of_le (by omega : 7 ≤ s)]
    norm_num

/-- B uses 128 instead of each of the six largest prime-plus-one factors
present in the complementary modulus. The old multiplier of z was two. -/
theorem clipped (s : ℕ) {z x B : ℚ} (hz : 0 ≤ z) (le : x ≤ z) (bp : 0 ≤ B)
    (all : (128:ℚ)^s*x ≤ B*loss s)
    (crossed : (128:ℚ)^s*z ≤ 128*(B*loss s)) :
    (64*(2^s*(z+x)-16*z))^7 ≤ 129^7*B*z^6 := by
  have powmono := (Odd.strictMono_pow (show Odd 7 from by decide) :
    StrictMono (fun x : ℚ => x^7)).monotone
  by_cases big : 4 ≤ s
  · obtain ⟨r,rp,ru,pay,rate⟩ := discount s big
    have initial := TiltedPrefix.omitted s le all crossed
    have err := mul_le_mul_of_nonneg_right pay hz
    have extra := mul_le_mul_of_nonneg_left (show z+x ≤ 2*z by linarith)
      (mul_nonneg (sub_nonneg.mpr ru) (show (0:ℚ) ≤ 2^s by positivity))
    have step : 64*(2^s*(z+x)-16*z) ≤ r*(64*(2^s*(z+x))) := by linarith
    calc
      _ ≤ (r*(64*(2^s*(z+x))))^7 := powmono step
      _ = r^7*(64*(2^s*(z+x)))^7 := mul_pow ..
      _ ≤ r^7*(129^7*(B*loss s)*z^6) := mul_le_mul_of_nonneg_left initial (by positivity)
      _ = (r^7*loss s)*(129^7*B*z^6) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) rate
  · have low : (2:ℚ)^s ≤ 8 := by
      have := Nat.lt_of_not_ge big
      interval_cases s <;> norm_num
    have short := mul_le_mul_of_nonneg_left (show z+x ≤ 2*z by linarith)
      (show (0:ℚ) ≤ 2^s by positivity)
    have cap := mul_le_mul_of_nonneg_right low hz
    have step : 64*(2^s*(z+x)-16*z) ≤ 0 := by linarith
    exact (powmono step).trans (by norm_num; positivity)

end PrimeFactors.TiltedClipping
