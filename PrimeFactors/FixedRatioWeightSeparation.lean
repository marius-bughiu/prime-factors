import PrimeFactors.QuotientStripCoverBudget
import PrimeFactors.QuotientStripFixedRationalPrimeBand

/-!
# Which weights minimize the number of sums in the fixed 3:2 band?

A pair of integer weights with a different ratio misses the center slope by
at least a half. Its cost is therefore at least linear in the radius. The
weights (3,2) have quadratic cost there. All counts use the actual rounded
integer trace enclosure before arithmetic screening.
-/

namespace PrimeFactors.FixedRatioWeightSeparation

open QuotientStripCoverBudget (labels)
open QuotientStripAdaptiveTrace (enclosure rounded_of_pairwise)
open QuotientStripTraceWidth (upperTrace lowerTrace)
set_option exponentiation.threshold 4096

noncomputable def count (K r : ℝ) (a b : ℕ) :=
  labels K (3/2-r) (3/2+r) a b

/-- Cross multiplication makes the mismatch a nonzero half-integer. -/
theorem half_step {a b : ℕ} (different : 2*a≠3*b) : (1:ℝ)/2≤|(a:ℝ)-b*(3/2)| := by
  rcases lt_or_gt_of_ne different with h | h
  · have gap : 2*(a:ℝ)+1≤3*b := by exact_mod_cast (show 2*a+1≤3*b by omega)
    rw [abs_of_nonpos (by linarith only [gap])]
    linarith only [gap]
  · have gap : 3*(b:ℝ)+1≤2*a := by exact_mod_cast (show 3*b+1≤2*a by omega)
    rw [abs_of_nonneg (by linarith only [gap])]
    linarith only [gap]

/-- The matched weights retain the quadratic width after inward rounding. -/
theorem matched {K r : ℝ} (kp : 0<K) (rn : 0≤r) (small : r≤1/2) :
    (count K r 3 2:ℝ)+1 ≤ K*r^2/2+2 := by
  have arc := QuotientStripRationalTrace.arc_radius (a:=3) (b:=2)
    (lo:=3/2-r) (hi:=3/2+r) (r:=r) kp (by linarith) (by linarith) (by decide)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; ring_nf; norm_num) (by push_cast; ring_nf; norm_num)
  have span := rounded_of_pairwise (by positivity) arc
  unfold count labels
  rw [Int.card_Icc]
  by_cases pos : 0≤upperTrace K (3/2-r) (3/2+r) 3 2+1-lowerTrace K (3/2-r) (3/2+r) 3 2
  · have coe := Int.toNat_of_nonneg pos
    have real := congrArg (fun x : ℤ => (x:ℝ)) coe
    push_cast at real span ⊢
    linarith only [real,span]
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    push_cast
    nlinarith only [mul_nonneg kp.le (sq_nonneg r)]

/-- Every different weight ratio incurs a cost linear in the public radius. -/
theorem other {K r : ℝ} {a b : ℕ} (kp : 0<K) (rn : 0≤r) (small : r≤1/2)
    (room : 36≤K*r) (different : 2*a≠3*b) :
    K*r<264*((count K r a b:ℝ)+1) := by
  have span := QuotientStripCoverBudget.at_ratio (a:=a) (b:=b) (ρ:=3/2)
    (lo:=3/2-r) (hi:=3/2+r) kp (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith only [room])
  have gap := mul_le_mul_of_nonneg_left (half_step different) (mul_nonneg kp.le rn)
  change _ < 264*((count K r a b:ℝ)+1) at span
  linarith only [gap,span]

/-- A uniform multiplicative penalty for using any nonproportional weights.
The additive unit keeps even a zero-cardinality matched enclosure meaningful. -/
theorem separation {K r : ℝ} {a b M : ℕ} (kp : 0<K) (rn : 0≤r) (small : r≤1/2)
    (room : 36≤K*r) (accuracy : 176*(M:ℝ)*r≤1) (scale : 2112*(M:ℝ)≤K*r)
    (different : 2*a≠3*b) :
    M*(count K r 3 2+1) < count K r a b+1 := by
  have lin := other kp rn small room different
  have quad := mul_le_mul_of_nonneg_left (matched kp rn small) (show 0≤264*(M:ℝ) by positivity)
  have main := mul_le_mul_of_nonneg_left accuracy (mul_nonneg kp.le rn)
  have comparison : (M:ℝ)*((count K r 3 2:ℝ)+1)<(count K r a b:ℝ)+1 := by
    nlinarith only [lin,quad,main,scale]
  exact_mod_cast comparison

private theorem root_bounds {N : ℕ} (lo : 2^2047≤N) : (2:ℝ)^1023≤Real.sqrt N := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact (by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast lo)

/-- Throughout both narrow RH population windows, a different weight ratio
costs over 2^493 times the matched count with one added to each count. -/
theorem narrow {N a b : ℕ} {r : ℝ} (lo : 2^2047≤N)
    (left : 5/(2:ℝ)^505≤r) (right : r≤15/(2:ℝ)^505) (different : 2*a≠3*b) :
    2^493*(count (Real.sqrt N) r 3 2+1) < count (Real.sqrt N) r a b+1 := by
  have big := root_bounds lo
  have rn := (by norm_num : (0:ℝ)≤5/2^505).trans left
  have bound := mul_le_mul big left (by norm_num) (Real.sqrt_nonneg _)
  apply separation (by linarith only [big]) rn (by linarith only [right])
    (by linarith only [bound]) _ _ different <;> push_cast <;> linarith only [right,bound]

/-- At radius 2^-38, the penalty for using any other slope exceeds 2^30. -/
theorem wide {N a b : ℕ} (lo : 2^2047≤N) (different : 2*a≠3*b) :
    2^30*(count (Real.sqrt N) (1/2^38) 3 2+1) <
      count (Real.sqrt N) (1/2^38) a b+1 := by
  have big := root_bounds lo
  apply separation (by linarith only [big]) (by norm_num) (by norm_num)
    (by linarith only [big]) _ _ different <;> push_cast <;> linarith only [big]

/-- No nonzero pair of nonnegative weights makes the full 2^-38 radius
cheap to enumerate, even when chosen after seeing the product. -/
theorem wide_floor {N a b : ℕ} (lo : 2^2047≤N) (weights : 0<a+b) :
    2^942<count (Real.sqrt N) (1/2^38) a b := by
  let K := Real.sqrt (N:ℝ)
  let r : ℝ := 1/2^38
  have big : (2:ℝ)^1023≤K := root_bounds lo
  have kp : 0<K := by linarith only [big]
  have sharp : (5/4:ℝ)*2^1023≤K := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact (by norm_num : ((5/4:ℝ)*2^1023)^2≤2^2047).trans (by exact_mod_cast lo)
  change 2^942<count K r a b
  by_cases ratio : 2*a=3*b
  · have bp : 2≤b := by omega
    have c := (QuotientStripCoverBudget.label_constraints (a:=a) (b:=b) (K:=K)
      (lo:=3/2-r) (hi:=3/2+r) kp (by norm_num [r]) (by norm_num [r]) (by norm_num [r])
      (by dsimp [r]; linarith only [big])).1
    have base := mul_le_mul (show (2:ℝ)≤b by exact_mod_cast bp) sharp (by positivity) (by positivity)
    have lb : (2:ℝ)^942 < (count K r a b:ℝ) := by
      dsimp only [r] at c ⊢
      change _ < 256*((count K (1/2^38) a b:ℝ)+1) at c
      linarith only [base,c]
    exact_mod_cast lb
  · have c := other (a:=a) (b:=b) (r:=r) kp (by norm_num [r]) (by norm_num [r])
      (by dsimp [r]; linarith only [big]) ratio
    have enough : (2:ℝ)^942 < (count K r a b:ℝ) := by
      dsimp only [r] at c ⊢
      linarith only [big,c]
    exact_mod_cast enough

/-- Among primitive pairs the matched slope determines both weights. -/
theorem primitive {a b : ℕ} (cop : Nat.Coprime a b) (slope : 2*a=3*b) : a=3 ∧ b=2 := by
  let d := b/2
  have left : a=3*d := by dsimp [d]; omega
  have right : b=2*d := by dsimp [d]; omega
  have common : d∣Nat.gcd a b := Nat.dvd_gcd ⟨3,by rw [left,mul_comm]⟩ ⟨2,by rw [right,mul_comm]⟩
  rw [cop.gcd_eq_one] at common
  have unit := Nat.dvd_one.mp common
  simp [left,right,unit]

/-- The matched primitive pair alone attains the minimum raw-label count
at any radius between the two narrow endpoints, for every full-width product. -/
theorem unique_narrow {N a b : ℕ} {r : ℝ} (lo : 2^2047≤N)
    (left : 5/(2:ℝ)^505≤r) (right : r≤15/(2:ℝ)^505) (cop : Nat.Coprime a b) :
    count (Real.sqrt N) r a b≤count (Real.sqrt N) r 3 2 ↔ a=3 ∧ b=2 := by
  constructor
  · intro better
    apply primitive cop
    by_contra h
    have worse := narrow lo left right h
    omega
  · rintro ⟨rfl,rfl⟩
    exact le_rfl

end PrimeFactors.FixedRatioWeightSeparation
