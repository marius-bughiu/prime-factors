import PrimeFactors.QuotientStripPellWidth

/-!
# Trace constraints from a budget for all rounded labels

The number of distinct integers between the two public endpoints is charged
with one additional unit for the bin. If a bin supplies enough width relative
to this charge, its weights have a bounded denominator and a small slope
error at every ratio in the bin.
-/

namespace PrimeFactors.QuotientStripCoverBudget
open QuotientStripTraceWidth

/-- Cardinality of the closed set of candidate first traces. Empty or reversed
intervals have cardinality zero. -/
noncomputable def labels (K low high : ℝ) (a b : ℕ) : ℕ :=
  (Finset.Icc (lowerTrace K low high a b) (upperTrace K low high a b)).card

/-- The two basic constraints use the actual number of rounded trace labels
plus one, including bins that contain no labels. -/
theorem label_constraints {K lo hi : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤lo) (order : lo≤hi)
    (two : hi≤2) (room : 72≤K*(hi-lo)) :
    (b:ℝ)*K*(hi-lo)^2<256*((labels K lo hi a b:ℝ)+1) ∧
      K*(hi-lo)*|(a:ℝ)-Real.sqrt (lo*hi)*b|<8*((labels K lo hi a b:ℝ)+1) := by
  apply QuotientStripPellWidth.rounded_budget kp one order two room
  unfold labels
  rw [Int.card_Icc]
  exact_mod_cast (show upperTrace K lo hi a b-lowerTrace K lo hi a b+2≤
    (((upperTrace K lo hi a b+1-lowerTrace K lo hi a b).toNat:ℕ):ℤ)+1 by omega)

/-- The mismatch bound applies at every ratio in the same bin. -/
theorem at_ratio {K lo hi ρ : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤lo)
    (rl : lo≤ρ) (rh : ρ≤hi) (two : hi≤2) (room : 72≤K*(hi-lo)) :
    K*(hi-lo)*|(a:ℝ)-b*ρ|<264*((labels K lo hi a b:ℝ)+1) := by
  let θ := Real.sqrt (lo*hi)
  have order := rl.trans rh
  have lower : lo≤θ := (Real.le_sqrt (by linarith) (mul_nonneg (by linarith) (by linarith))).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left order (show 0≤lo by linarith)])
  have upper : θ≤hi := Real.sqrt_le_iff.mpr ⟨by linarith,by
    nlinarith only [mul_le_mul_of_nonneg_right order (show 0≤hi by linarith)]⟩
  have near : |θ-ρ|≤hi-lo := abs_le.mpr ⟨by linarith,by linarith⟩
  have bn := Nat.cast_nonneg b (α:=ℝ)
  have gap : |(a:ℝ)-b*ρ|≤|(a:ℝ)-θ*b|+(hi-lo)*b := calc
    _ = |((a:ℝ)-θ*b)+(θ-ρ)*b| := by congr 1; ring
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg bn]; exact add_le_add_left (mul_le_mul_of_nonneg_right near bn) _
  obtain ⟨wc,mc⟩ := label_constraints (a:=a) (b:=b) kp one order two room
  change K*(hi-lo)*|(a:ℝ)-θ*b|<_ at mc
  nlinarith only [wc,mc,mul_le_mul_of_nonneg_left gap (mul_nonneg kp.le (sub_nonneg.mpr order))]

/-- For a bin covering at least its proportional share of the requested
width, the budget alone bounds both its denominator and its error at every
covered ratio. The linear-only case b=0 cannot meet this efficiency test. -/
theorem efficient {K lo hi ρ T : ℝ} {a b : ℕ} (tp : 0<T) (scale : 144*T≤K)
    (one : 1≤lo) (rl : lo≤ρ) (rh : ρ≤hi) (two : hi≤2) (weights : 0<a+b)
    (budget : (labels K lo hi a b:ℝ)+1≤2*T*(hi-lo)) :
    0<b ∧ (b:ℝ)*K<1024*T^2 ∧ K*|(a:ℝ)-b*ρ|<528*T := by
  let δ := hi-lo
  let C : ℝ := (labels K lo hi a b:ℝ)+1
  have cp : 1≤C := by dsimp only [C]; linarith only [Nat.cast_nonneg (labels K lo hi a b) (α:=ℝ)]
  change C≤2*T*δ at budget
  have full := cp.trans budget
  have dp : 0<δ := pos_of_mul_pos_right (by linarith only [full] : 0<2*T*δ) (by positivity)
  have kp : 0<K := (by positivity : 0<144*T).trans_le scale
  have room : 72≤K*δ := by nlinarith only [full,mul_le_mul_of_nonneg_right scale dp.le]
  obtain ⟨wc,mc⟩ := label_constraints (a:=a) (b:=b) kp one (rl.trans rh) two room
  change (b:ℝ)*K*δ^2<256*C at wc
  change K*δ*|(a:ℝ)-Real.sqrt (lo*hi)*b|<8*C at mc
  have main := at_ratio (a:=a) (b:=b) kp one rl rh two room
  change K*δ*|(a:ℝ)-b*ρ|<264*C at main
  have bp : 0<b := by
    by_contra! neg
    have zero : b=0 := by omega
    have ap : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
    simp only [zero,Nat.cast_zero,mul_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg a : 0≤(a:ℝ))] at mc
    have high := mul_le_mul_of_nonneg_left ap (mul_nonneg kp.le dp.le)
    have low := mul_le_mul_of_nonneg_right scale dp.le
    nlinarith only [mc,budget,high,low,mul_pos tp dp]
  have scaled : (b:ℝ)*K*δ<512*T := by
    apply lt_of_mul_lt_mul_right (a:=δ) _ dp.le
    nlinarith only [wc,budget]
  refine ⟨bp,?_,?_⟩
  · have start := mul_le_mul_of_nonneg_left full (by positivity : 0≤(b:ℝ)*K)
    have stop := mul_lt_mul_of_pos_right scaled (by positivity : 0<2*T)
    nlinarith only [start,stop]
  · apply lt_of_mul_lt_mul_right (a:=δ) _ dp.le
    nlinarith only [main,budget]

end PrimeFactors.QuotientStripCoverBudget
