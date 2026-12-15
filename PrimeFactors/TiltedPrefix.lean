import PrimeFactors.TiltedTraceScale
import PrimeFactors.TiltedNested
import Mathlib.Tactic

/-! A sharper interpolation for the character rectangle count. The first
omitted prime crosses the threshold. All omitted factors cost at least
128 each. Both inequalities constrain the same omitted product. -/
namespace PrimeFactors.TiltedPrefix

/-- On z/128 ≤ x ≤ z this polynomial is nonnegative. Substitute the two
nonnegative distances to the endpoints and check the coefficients. -/
private theorem polynomial (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ 129^7 * (u+v) * (u+128*v)^6 - (64*((u+128*v)+(u+v)))^7 := by
  ring_nf
  positivity

theorem interpolate {z x : ℚ} (le : x ≤ z) :
    (64*(z+x))^7 ≤ 129^7 * max x (z/128) * z^6 := by
  rcases le_total x (z/128) with low|high
  · rw [max_eq_right low]
    have upper : 64*(z+x) ≤ 129*z/2 := by linarith
    have result := (Odd.strictMono_pow (show Odd 7 from by decide)).monotone upper
    convert result using 1
    ring
  · rw [max_eq_left high]
    have h := polynomial ((128*x-z)/127) ((z-x)/127) (by linarith) (by linarith)
    rw [show (128*x-z)/127+(z-x)/127=x by ring,
        show (128*x-z)/127+128*((z-x)/127)=z by ring] at h
    exact sub_nonneg.mp h

/-- Let z be the area term, x the error for the retained prefix, and A
the error for the complete product. The output is a seventh-power bound,
so the forecast can round by integer root extraction alone. -/
theorem omitted (s : ℕ) {z x A : ℚ} (le : x ≤ z)
    (all : (128:ℚ)^s*x ≤ A) (crossed : (128:ℚ)^s*z ≤ 128*A) :
    (64*(2^s*(z+x)))^7 ≤ 129^7*A*z^6 := by
  have cost : (128:ℚ)^s * max x (z/128) ≤ A := by
    rcases le_total x (z/128) with h|h
    · rw [max_eq_right h, ←mul_div_assoc]
      linarith
    · rwa [max_eq_left h]
  calc
    _ = (128:ℚ)^s * (64*(z+x))^7 := by
      rw [show 64*(2^s*(z+x))=2^s*(64*(z+x)) by ring, mul_pow, ←pow_mul, mul_comm s, pow_mul]
      norm_num
    _ ≤ 128^s * (129^7 * max x (z/128) * z^6) :=
      mul_le_mul_of_nonneg_left (interpolate le) (by positivity)
    _ = 129^7 * (128^s * max x (z/128)) * z^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cost (by positivity)) (by positivity)

/- The schedule has 57 levels. A group ends at the indicated failure count.
The two middle fields bound the sum of the shell sizes in this group and
the number of remaining rows at its START, in units of 2^360, rounded up.
The last entry is the common number of chunks. The companion experiment
recomputes these data from the four Euler products. -/
abbrev Block := ℕ × ℕ × ℕ × ℕ

abbrev periods : ℕ := 2410320
abbrev previous : ℕ := 283423192961114002642167126082696343447914581770491409627540821923147989396100069958793697814337676128779739566800889708544

noncomputable def groups : List Block :=
  -- BEGIN GROUPS
  [(4, 296065, 12976184978473, 1),
   (5, 811568, 739485615503, 2),
   (6, 2304994, 62419766261, 10),
   (7, 5501295, 4406419977, 57),
   (8, 11258774, 264888093, 330),
   (9, 20063505, 13763889, 1916),
   (10, 31507830, 635283, 11211),
   (11, 44024493, 35354, 65144),
   (12, 55161142, 9803, 219120),
   (14, 126396293, 7270, 301290),
   (16, 111163569, 3996, 344332),
   (19, 88988341, 1705, 401720),
   (23, 24435736, 288, 482064),
   (28, 1401040, 11, 602580),
   (34, 8304, 1, 803440),
   (43, 2, 1, 1205160),
   (56, 1, 1, 2410320)]
  -- END GROUPS

noncomputable def widthAt (T c : ℕ) := (T+c-1)/c

/-- Only the increment over the previous chunk count is charged to a tail. -/
noncomputable def chargeAt (T prior : ℕ) : List Block → ℕ
  | [] => 0
  | (_,A,G,c)::rest => A*widthAt T c + G*(c-prior) + chargeAt T c rest

noncomputable def validAt (T start prior : ℕ) : List Block → Bool
  | [] => start == 57
  | (last,_,_,c)::rest =>
    decide (start ≤ last ∧ prior < c ∧ c ≤ T ∧
      T ≤ c*widthAt T c ∧ widthAt T c ≤ T) && validAt T (last+1) c rest

noncomputable abbrev width := widthAt periods
noncomputable abbrev charge := chargeAt periods
noncomputable abbrev valid := validAt periods

/-- Finite arithmetic on the displayed group bounds. The derivation of the
inputs from all public rows is separate from this numerical certificate. -/
theorem budget :
    valid 0 0 groups = true ∧
    charge 0 groups * 2^360 = 40219532008714807854947623338734173629907855587069276362526392789661568861084991839355053945264328303074955449359430320128 ∧
    charge 0 groups * 2^360 < 2^404 ∧
    7 * (charge 0 groups * 2^360) < previous := by
  decide +kernel

/-- The prior modulus repeats factors 5, 11 and 31 of 293#/6.
Its row budget uses 1705 times half the totient of 293#. -/
theorem baseline :
    (primorial 293).totient / 2 * 1705 + TiltedTraceBand.height = previous := by
  rw [wideScale_exact_rows.2]
  decide +kernel

/-- Period of the tests at primes 19 through 307. -/
abbrev period : ℕ := TiltedNested.modulus / (5*7*11*13*17)

theorem span :
    periods = (2*TiltedNested.height+2*period-3)/period ∧
    period*periods < TiltedNested.limit := by
  decide +kernel

end PrimeFactors.TiltedPrefix
