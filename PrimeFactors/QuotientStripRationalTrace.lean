import PrimeFactors.QuotientStripTraceWitnesses

/-!
# A quadratic width bound around a rational factor ratio

For weights (a,b), the normalized trace a/t+b*t has its minimum at
t=sqrt(a/b). Its deviation from that value is exactly b*(t-sqrt(a/b))²/t.
This gives a uniform width bound on bins containing the rational center.
-/

namespace PrimeFactors.QuotientStripRationalTrace

open QuotientStripTraceWidth QuotientStripTraceWitnesses QuotientStripAdaptiveTrace

/-- The full unrounded weighted sum changes by at most this quadratic amount. -/
theorem arc_radius {K lo hi r : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤lo) (order : lo≤hi)
    (bp : 0<b) (left : lo*(b:ℝ)≤a) (right : (a:ℝ)≤hi*b)
    (rl : (a:ℝ)/b-lo≤r) (rh : hi-(a:ℝ)/b≤r) :
    ∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
    ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
    |trace K a b x-trace K a b y|≤K*(b:ℝ)*r^2/4 := by
  let u := Real.sqrt lo
  let v := Real.sqrt hi
  let s := Real.sqrt ((a:ℝ)/b)
  have breal : 0<(b:ℝ) := by exact_mod_cast bp
  have u1 : 1≤u := Real.le_sqrt_of_sq_le (by simpa using one)
  have up : 0<u := by linarith only [u1]
  have uv : u≤v := Real.sqrt_le_sqrt order
  have vp := up.trans_le uv
  have us : u≤s := Real.sqrt_le_sqrt ((le_div_iff₀ breal).2 left)
  have sv : s≤v := Real.sqrt_le_sqrt ((div_le_iff₀ breal).2 right)
  have s2 : s^2=(a:ℝ)/b := Real.sq_sqrt (by positivity)
  have aeq : (a:ℝ)=b*s^2 := by rw [s2,mul_div_cancel₀ _ breal.ne']
  have u2 : u^2=lo := Real.sq_sqrt (by linarith)
  have v2 : v^2=hi := Real.sq_sqrt (by linarith)
  have ls : s-u≤r/2 := by
    nlinarith only [u2,s2,rl,mul_nonneg (sub_nonneg.mpr us) (show 0≤s+u-2 by linarith only [u1,us])]
  have rs : v-s≤r/2 := by
    nlinarith only [v2,s2,rh,mul_nonneg (sub_nonneg.mpr sv) (show 0≤v+s-2 by linarith only [u1,us,sv])]
  let base := 2*K*b*s
  let width := K*(b:ℝ)*r^2/4
  have values (x : ℝ) (hx : x∈Set.Icc (K/v) (K/u)) :
      0≤trace K a b x-base ∧ trace K a b x-base≤width := by
    have xp := (div_pos kp vp).trans_le hx.1
    let t := K/x
    have ut : u≤t := (le_div_iff₀ xp).2 (by linarith only [(le_div_iff₀ up).mp hx.2])
    have tv : t≤v := (div_le_iff₀ xp).2 (by linarith only [(div_le_iff₀ vp).mp hx.1])
    have tp := up.trans_le ut
    have exact' : trace K a b x-base=K*(b:ℝ)*(t-s)^2/t := by
      unfold trace
      dsimp [base,t]
      rw [aeq]
      field_simp
      ring
    have gap : |t-s|≤r/2 := abs_le.mpr
      ⟨by linarith only [ut,ls],by linarith only [tv,rs]⟩
    have square := pow_le_pow_left₀ (abs_nonneg (t-s)) gap 2
    rw [sq_abs] at square
    have bound : (t-s)^2/t≤(r/2)^2 :=
      (div_le_iff₀ tp).2 (square.trans (le_mul_of_one_le_right (sq_nonneg _) (u1.trans ut)))
    rw [exact']
    refine ⟨by positivity,?_⟩
    change K*(b:ℝ)*(t-s)^2/t≤K*(b:ℝ)*r^2/4
    calc _ = (K*b)*((t-s)^2/t) := by ring
         _ ≤ (K*b)*((r/2)^2) := mul_le_mul_of_nonneg_left bound (by positivity)
         _ = _ := by ring
  intro x hx y hy
  obtain ⟨xl,xh⟩ := values x hx
  obtain ⟨yl,yh⟩ := values y hy
  change |trace K a b x-trace K a b y|≤width
  exact abs_le.mpr ⟨by linarith only [yl,xh,xl,yh],by linarith only [xl,yh,yl,xh]⟩

/-- Counting the closed integer trace interval and allowing one additional
unit gives an additive two alongside the real quadratic width. -/
theorem peak_radius {K lo hi r : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤lo) (order : lo≤hi)
    (bp : 0<b) (left : lo*(b:ℝ)≤a) (right : (a:ℝ)≤hi*b)
    (rl : (a:ℝ)/b-lo≤r) (rh : hi-(a:ℝ)/b≤r) :
    ((liveLabels K lo hi a b).card:ℝ)+1≤K*(b:ℝ)*r^2/4+2 := by
  have wn : 0≤K*(b:ℝ)*r^2/4 := by positivity
  have span := rounded_of_pairwise wn (arc_radius kp one order bp left right rl rh)
  by_cases dom : firstX K hi≤lastX K lo
  · simp only [liveLabels,if_pos dom,enclosure,Int.card_Icc]
    by_cases ord : 0≤upperTrace K lo hi a b+1-lowerTrace K lo hi a b
    · have coe : (((upperTrace K lo hi a b+1-lowerTrace K lo hi a b).toNat:ℕ):ℝ)
          = ((upperTrace K lo hi a b+1-lowerTrace K lo hi a b:ℤ):ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg ord
      rw [coe]
      push_cast
      linarith only [span]
    · have zero := Int.toNat_eq_zero.mpr (le_of_lt (lt_of_not_ge ord))
      rw [zero]
      push_cast
      linarith only [wn]
  · simp only [liveLabels,if_neg dom,Finset.card_empty,Nat.cast_zero,zero_add]
    linarith only [wn]

/-- An interval ending at the rational center uses its defining numerator
and denominator as weights. -/
theorem peak {K lo hi : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤lo) (order : lo≤hi)
    (_two : hi≤2) (bp : 0<b) (center : (a:ℝ)=(b:ℝ)*hi) :
    ((liveLabels K lo hi a b).card:ℝ)+1≤K*(b:ℝ)*(hi-lo)^2/4+2 := by
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have ratio : (a:ℝ)/b=hi := (div_eq_iff br.ne').mpr (by linarith only [center])
  apply peak_radius kp one order bp
  · rw [center,mul_comm (b:ℝ) hi]
    exact mul_le_mul_of_nonneg_right order (Nat.cast_nonneg _)
  · rw [center,mul_comm (b:ℝ) hi]
  · rw [ratio]
  · rw [ratio]; linarith only [order]

end PrimeFactors.QuotientStripRationalTrace
