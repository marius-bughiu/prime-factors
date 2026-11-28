import PrimeFactors.FixedRatioBandRanks

/-! Relate the rank of the genuine 3:2 sum to the distance of its larger prime from 3p/2. -/
namespace PrimeFactors.FixedRatioRankGeometry
open FixedRatioBandRanks QuotientStripFixedRationalPrimeBand
set_option exponentiation.threshold 4096

/-- The distance of a genuine trace from √(24N) is quadratic in the
distance of the partner from 3p/2, with bounded denominator across this box. -/
theorem excess {U p q : ℝ} (up : 0<U) (pl : 7*U/8≤3*p/2) (ph : 3*p/2≤U)
    (ql : 7*U/8≤q) (qh : q≤U) :
    let s := q-3*p/2
    let e := 3*p+2*q-Real.sqrt (24*p*q)
    s^2≤2*U*e ∧ 7*U*e≤4*s^2 := by
  intro s e
  have pp : 0≤p := by linarith
  have qp : 0≤q := by linarith
  have gn : 0≤24*p*q := by positivity
  let g := Real.sqrt (24*p*q)
  have gs : g^2=24*p*q := Real.sq_sqrt gn
  have gl : 7*U/2≤g := (Real.le_sqrt (by positivity) gn).mpr (by
    nlinarith only [mul_le_mul pl ql (by positivity) (by positivity)])
  have gh : g≤4*U := Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith only [mul_le_mul ph qh qp (by positivity)]⟩
  have en : 0≤e := by
    apply sub_nonneg.mpr
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [sq_nonneg (3*p-2*q)]⟩
  have denom_low : 7*U≤3*p+2*q+g := by linarith only [pl,ql,gl]
  have denom_high : 3*p+2*q+g≤8*U := by linarith only [ph,qh,gh]
  have id : e*(3*p+2*q+g)=4*s^2 := by
    change (3*p+2*q-g)*(3*p+2*q+g)=4*(q-3*p/2)^2
    nlinarith only [gs]
  exact ⟨by nlinarith only [id,mul_le_mul_of_nonneg_left denom_high en],
    by nlinarith only [id,mul_le_mul_of_nonneg_left denom_low en]⟩

/-- In a fixed band containing the stationary point the index differs from
the real excess by more than zero and at most one. -/
theorem rank_window {p q w : ℕ} (pos : 0<p*q) (small : radius w≤1/2)
    (room : 6≤Real.sqrt ((p*q:ℕ):ℝ)*radius w) :
    let e := 3*(p:ℝ)+2*q-Real.sqrt (24*((p*q:ℕ):ℝ))
    e<(position p q w:ℝ) ∧ (position p q w:ℝ)≤e+1 := by
  intro e
  unfold position
  rw [bottom pos (by unfold radius; positivity) small room]
  push_cast
  dsimp only [e]
  push_cast
  have a := Int.le_ceil (Real.sqrt (24*((p*q:ℕ):ℝ)))
  have b := Int.ceil_lt_add_one (Real.sqrt (24*((p*q:ℕ):ℝ)))
  push_cast at a b
  exact ⟨by linarith only [b],by linarith only [a]⟩

/-- Quantitative index range for a translated prime-partner window. -/
theorem shell {p q w m n L T : ℕ} (pos : 0<p*q) (small : radius w≤1/2)
    (room : 6≤Real.sqrt ((p*q:ℕ):ℝ)*radius w)
    (pl : 7*(2:ℝ)^1024/8≤3*(p:ℝ)/2) (ph : 3*(p:ℝ)/2≤(2:ℝ)^1024)
    (ql : 7*(2:ℝ)^1024/8≤(q:ℝ)) (qh : (q:ℝ)≤(2:ℝ)^1024)
    (dl : (m:ℝ)*(2^512+1)≤|(q:ℝ)-3*p/2|) (dh : |(q:ℝ)-3*p/2|≤(n:ℝ)*(2^512+1))
    (lowMargin : 2*2^1024*L≤(m*(2^512+1))^2) (highMargin : 4*(n*(2^512+1))^2<7*2^1024*T) :
    (L:ℤ)<position p q w ∧ position p q w≤(T:ℤ) := by
  let e := 3*(p:ℝ)+2*q-Real.sqrt (24*(p*q:ℝ))
  obtain ⟨low',high'⟩ := excess (by positivity) pl ph ql qh
  change _ ≤ 2*2^1024*(3*(p:ℝ)+2*q-Real.sqrt (24*(p:ℝ)*q)) at low'
  have low : ((q:ℝ)-3*p/2)^2≤2*2^1024*e := by simpa only [e,mul_assoc] using low'
  have high : 7*2^1024*e≤4*((q:ℝ)-3*p/2)^2 := by simpa only [e,mul_assoc] using high'
  obtain ⟨rl,rh⟩ := rank_window pos small room
  push_cast at rl rh
  change e<(position p q w:ℝ) at rl
  change (position p q w:ℝ)≤e+1 at rh
  have a := pow_le_pow_left₀ (by positivity) dl 2
  have b := pow_le_pow_left₀ (abs_nonneg _) dh 2
  rw [sq_abs] at a b
  have f : 2*2^1024*(L:ℝ)≤((m:ℝ)*(2^512+1))^2 := by exact_mod_cast lowMargin
  have t : 4*((n:ℝ)*(2^512+1))^2<7*2^1024*(T:ℝ) := by exact_mod_cast highMargin
  refine ⟨?_,?_⟩
  · have lower : (L:ℝ)≤e := (mul_le_mul_left (by positivity : (0:ℝ)<2*2^1024)).mp
      (f.trans (a.trans low))
    exact_mod_cast lower.trans_lt rl
  · have upper : e<(T:ℝ) := (mul_lt_mul_left (by positivity : (0:ℝ)<7*2^1024)).mp
      (high.trans_lt ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤4)).trans_lt t))
    have h : (position p q w:ℝ)<(T:ℝ)+1 := rh.trans_lt (add_lt_add_right upper 1)
    have hi : position p q w<(T:ℤ)+1 := by exact_mod_cast h
    omega

theorem shell_constants :
    4*(32*(2^512+1))^2<7*2^1024*586 ∧
    2*2^1024*51200≤(320*(2^512+1))^2 ∧
    4*(384*(2^512+1))^2<7*2^1024*84261 ∧
    2*2^1024*524288≤(1024*(2^512+1))^2 ∧
    4*(1152*(2^512+1))^2<7*2^1024*758346 := by decide +kernel

end PrimeFactors.FixedRatioRankGeometry
