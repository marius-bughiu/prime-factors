import PrimeFactors.JacobiEighthParity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! # Odd-index Gaussian tails for two imaginary quadratic class numbers

The exact smoothed class-number formula is stated as an analytic input. The
kernel bound, odd-index geometric majorant, truncation and rounding estimates
are arithmetic and analytic inequalities about the displayed series.
See Cohen, §3.1, equation (1), https://www.numdam.org/item/JTNB_1989__1_1_117_0.pdf#page=7
and Johansson, *Rapid computation of special values of Dirichlet L-functions*,
equation (2), https://arxiv.org/pdf/2110.10583#page=1. -/

namespace PrimeFactors.SmoothedClassNumberTail

open Real MeasureTheory Set Finset
open scoped Topology
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
noncomputable section

noncomputable def erfc (z : ℝ) : ℝ := 2 / sqrt π * ∫ t : ℝ in Ioi z, exp (-(t^2))

private theorem erfc_bound {z : ℝ} (zp : 0<z) : erfc z ≤ exp (-(z^2))/(sqrt π*z) := by
  have g : IntegrableOn (fun t : ℝ => exp (-(t^2))) (Ioi z) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).integrableOn (s:=Ioi z)
  have f := integrableOn_exp_mul_Ioi (by linarith : -2*z<0) z
  have cmp : (∫ t : ℝ in Ioi z, exp (-(t^2))) ≤
      ∫ t : ℝ in Ioi z, exp (z^2)*exp ((-2*z)*t) := by
    apply setIntegral_mono_on g (f.const_mul _) measurableSet_Ioi
    intro t _
    rw [←exp_add,exp_le_exp]
    nlinarith [sq_nonneg (t-z)]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -2*z<0)] at cmp
  unfold erfc
  refine (mul_le_mul_of_nonneg_left cmp (by positivity : 0≤2/sqrt π)).trans_eq ?_
  have eq : exp (z^2)*exp ((-2*z)*z)=exp (-(z^2)) := by rw [←exp_add]; congr 1; ring
  rw [←eq]
  field_simp [zp.ne',(sqrt_pos.mpr pi_pos).ne']; ring

noncomputable def kernel (d n : ℝ) : ℝ :=
  erfc (n*sqrt π/sqrt d) + sqrt d/(π*n)*exp (-(π*n^2/d))

theorem kernel_bound {d n : ℝ} (dp : 0<d) (np : 0<n) :
    |kernel d n| ≤ 2*sqrt d/(π*n)*exp (-(π*n^2/d)) := by
  have sp := sqrt_pos.mpr dp
  have pp := sqrt_pos.mpr pi_pos
  have ep : 0≤erfc (n*sqrt π/sqrt d) := by
    apply mul_nonneg (by positivity : 0≤2/sqrt π)
    exact integral_nonneg (fun _ => (exp_pos _).le)
  have bd := erfc_bound (show 0<n*sqrt π/sqrt d by positivity)
  have arg : (n*sqrt π/sqrt d)^2=π*n^2/d := by
    rw [div_pow,mul_pow,sq_sqrt pi_pos.le,sq_sqrt dp.le]; ring
  rw [arg] at bd
  have den : exp (-(π*n^2/d))/(sqrt π*(n*sqrt π/sqrt d)) =
      sqrt d/(π*n)*exp (-(π*n^2/d)) := by
    rw [show sqrt π*(n*sqrt π/sqrt d)=π*n/sqrt d by
      calc _ = (sqrt π)^2*n/sqrt d := by ring
           _ = _ := by rw [sq_sqrt pi_pos.le]]
    field_simp [np.ne',sp.ne',pi_ne_zero]; ring
  rw [den] at bd
  unfold kernel
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ _ := add_le_add_right bd _
       _ = _ := by ring

noncomputable def term (χ : ℕ → ℝ) (d : ℝ) (j : ℕ) : ℝ :=
  χ (2*j+1) * kernel d (2*(j:ℝ)+1)

noncomputable def error (d X : ℝ) : ℝ :=
  sqrt d*d/(2*π^2*X^2)*exp (-(π*X^2/d))

/-- Each omitted positive odd index is at least X+2(j+1). The tangent to its
squared exponent gives a geometric majorant with an explicit starting factor. -/
theorem odd_tail {d X : ℝ} (dp : 0<d) (xp : 0<X) (K : ℕ) (start : X+1≤2*(K:ℝ))
    (χ : ℕ → ℝ) (unit : ∀ n, |χ n|≤1) :
    |∑' j : ℕ, term χ d (j+K)| ≤ error d X := by
  let v := 4*π*X/d
  let A := 2*sqrt d/(π*X)*exp (-(π*X^2/d))
  let r := exp (-v)
  have vp : 0<v := by dsimp [v]; positivity
  have rp : 0<r := exp_pos _
  have r1 : r<1 := by simpa only [r,exp_lt_one_iff,neg_neg_iff_pos] using vp
  have ap : 0≤A := by dsimp [A]; positivity
  have point (j : ℕ) : |term χ d (j+K)| ≤ (A*r)*r^j := by
    let n : ℝ := 2*((j:ℝ)+K)+1
    have jp : 0≤(j:ℝ) := Nat.cast_nonneg _
    have nx : X + 2*((j:ℝ)+1) ≤ n := by dsimp [n]; linarith
    have xn : X≤n := by linarith
    have np : 0<n := xp.trans_le xn
    have sq : X^2+4*X*((j:ℝ)+1)≤n^2 := by
      have h := mul_le_mul_of_nonneg_left nx (by positivity : 0≤2*X)
      nlinarith only [h,sq_nonneg (n-X)]
    have expo : exp (-(π*n^2/d)) ≤ exp (-(π*X^2/d))*r*r^j := by
      simp only [r,←exp_nat_mul,←exp_add,exp_le_exp,v]
      calc
        _ ≤ -(π*(X^2+4*X*((j:ℝ)+1))) / d := by
          rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left sq pi_pos.le) dp.le)
        _ = _ := by ring
    rw [term,abs_mul]
    push_cast
    change |χ (2*(j+K)+1)| * |kernel d n| ≤ _
    calc
      _ ≤ 1 * (2*sqrt d/(π*n)*exp (-(π*n^2/d))) :=
        mul_le_mul (unit _) (kernel_bound dp np) (abs_nonneg _) (by norm_num)
      _ ≤ 2*sqrt d/(π*X)*(exp (-(π*X^2/d))*r*r^j) := by
        rw [one_mul]
        exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left xn pi_pos.le)) expo (exp_pos _).le (by positivity)
      _ = _ := by dsimp only [A]; ring
  have geom := (summable_geometric_of_lt_one rp.le r1).mul_left (A*r)
  have sm : Summable (fun j : ℕ => term χ d (j+K)) := (Summable.of_norm_bounded _ geom (fun j => by simpa only [Real.norm_eq_abs] using point j))
  have total : |∑' j : ℕ, term χ d (j+K)| ≤ ∑' j : ℕ, (A*r)*r^j :=
    (norm_tsum_le_tsum_norm sm.norm).trans (sm.norm.tsum_le_tsum (fun j => point j) geom)
  rw [tsum_mul_left,tsum_geometric_of_lt_one rp.le r1] at total
  have ev : r*exp v=1 := by dsimp [r]; rw [←exp_add]; simp
  have rv : r*v≤1-r := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp v) rp.le
    nlinarith only [h,ev]
  have last : (A*r)*(1-r)⁻¹ ≤ A/v := by
    rw [←div_eq_mul_inv,div_le_div_iff₀ (by linarith) vp]
    nlinarith only [mul_le_mul_of_nonneg_left rv ap]
  refine total.trans (last.trans_eq ?_)
  dsimp only [A,v,error]
  field_simp [dp.ne',xp.ne',pi_ne_zero]
  ring

/-- Number of positive odd indices to evaluate. Computed entirely in integers. -/
def terms (N : ℕ) := 42273 * N.sqrt / 2000

/-- Uniform inner endpoint measured in units of the square root of N. -/
noncomputable def thresholdScale : ℝ := 4227299/100000

private theorem root_bounds {N : ℕ} (wide : 2^2047≤N) (cap : N<2^2048) :
    5000000≤sqrt (N:ℝ) ∧ sqrt (N:ℝ) ≤ 2^1024 := by
  have lo : 5000000^2≤N := (show 5000000^2≤2^2047 by decide +kernel).trans wide
  have hi : N≤(2^1024)^2 := cap.le.trans_eq (by rw [←pow_mul])
  exact ⟨(le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast lo),
    (sqrt_le_left (by positivity)).mpr (by exact_mod_cast hi)⟩

/-- The last retained odd index lies below 42.273√N. The extra room in the
integer construction also gives the start inequality used by `odd_tail`. -/
theorem cutoff {N : ℕ} (wide : 2^2047≤N) (cap : N<2^2048) :
    thresholdScale*sqrt (N:ℝ)+1 ≤ 2*(terms N:ℝ) ∧ 2*(terms N:ℝ) ≤ 42.273*sqrt (N:ℝ) := by
  have lo := (root_bounds wide cap).1
  have h : (N.sqrt:ℝ)≤sqrt (N:ℝ) := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (show N.sqrt^2≤N by simpa [sq] using Nat.sqrt_le N))
  have h' : sqrt (N:ℝ)≤(N.sqrt:ℝ)+1 := (sqrt_le_left (add_nonneg (Nat.cast_nonneg _) zero_le_one)).mpr
    (by exact_mod_cast (show N≤(N.sqrt+1)^2 by simpa [sq] using (Nat.lt_succ_sqrt N).le))
  have dl : 42273*N.sqrt<2000*(terms N+1) := Nat.lt_mul_div_succ _ (by decide)
  have dh : (terms N)*2000≤42273*N.sqrt := Nat.div_mul_le_self ..
  have dl' : (42273:ℝ)*N.sqrt < 2000*((terms N:ℝ)+1) := by exact_mod_cast dl
  have dh' : (terms N:ℝ)*2000 ≤ 42273*N.sqrt := by exact_mod_cast dh
  constructor <;> dsimp only [thresholdScale] <;> linarith

private theorem normalize_error {a R : ℝ} (ap : 0<a) (rp : 0<R) :
    error (a*R^2) (thresholdScale*R) =
      (sqrt a*a/(2*π^2*thresholdScale^2))*(R*exp (-(π*thresholdScale^2/a))) := by
  rw [error,sqrt_mul ap.le,sqrt_sq rp.le,show π*(thresholdScale*R)^2/(a*R^2)=π*thresholdScale^2/a by
    field_simp [ap.ne',rp.ne']; ring]
  field_simp [ap.ne',rp.ne',pi_ne_zero,show thresholdScale≠0 by norm_num [thresholdScale]]
  ring

private theorem decay {R : ℝ} (cap : R≤2^1024) :
    let z := exp (-(π*thresholdScale^2/8))
    R*z ≤ 3096 ∧ z≤1/4096 := by
  let x := π*thresholdScale^2/8
  let t : ℝ := 29/400
  have low : 1012*log 2+4*t ≤ x := by
    dsimp [x,thresholdScale,t]; linarith only [pi_gt_d6,log_two_lt_d9]
  have step : (1+t)^4 ≤ (exp t)^4 :=
    pow_le_pow_left₀ (by dsimp [t]; positivity) (by linarith only [add_one_le_exp t]) _
  have pow (y : ℝ) (n : ℕ) : exp ((n:ℝ)*y)=(exp y)^n := exp_nat_mul ..
  have lowexp : 2^1012*(1+t)^4 ≤ exp x := by
    apply (mul_le_mul_of_nonneg_left step (by positivity : (0:ℝ)≤2^1012)).trans
    calc
      (2:ℝ)^1012*(exp t)^4 = exp (1012*log 2 +4*t) := by
        rw [exp_add,show exp (1012*log 2)=(2:ℝ)^1012 by
          exact (pow (log 2) 1012).trans (by rw [exp_log (by norm_num)]),show exp (4*t)=(exp t)^4 by simpa using pow t 4]
      _ ≤ _ := exp_le_exp.mpr low
  have inv := (mul_le_mul_of_nonneg_left lowexp (exp_pos (-x)).le).trans_eq
    (show exp (-x)*exp x=1 by rw [←exp_add]; simp)
  have upper := mul_le_mul_of_nonneg_right cap (exp_pos (-x)).le
  change R*exp (-x)≤3096 ∧ exp (-x)≤1/4096
  dsimp only [t] at inv
  norm_num1 at inv upper
  constructor <;> linarith only [inv,upper,(exp_pos (-x))]

/-- The sum of the two absolute truncation bounds is below 1.99, for every
full-size input. This uses the much faster decay at conductor 4N. -/
theorem both_errors {N : ℕ} (wide : 2^2047≤N) (cap : N<2^2048) :
    error (4*(N:ℝ)) (thresholdScale*sqrt N) + error (8*(N:ℝ)) (thresholdScale*sqrt N) < 1.99 := by
  let R := sqrt (N:ℝ)
  have rp : 0<R := lt_of_lt_of_le (by norm_num : (0:ℝ)<5000000) (root_bounds wide cap).1
  have sqR : R^2=(N:ℝ) := sq_sqrt (by positivity)
  change error (4*(N:ℝ)) (thresholdScale*R) + error (8*(N:ℝ)) (thresholdScale*R) < _
  rw [←sqR,normalize_error (by norm_num) rp,normalize_error (by norm_num) rp]
  let z := exp (-(π*thresholdScale^2/8))
  obtain ⟨scaled,tiny⟩ := decay (root_bounds wide cap).2
  change R*z≤3096 at scaled
  change z≤1/4096 at tiny
  have zpos : 0≤z := (exp_pos _).le
  have d4 : exp (-(π*thresholdScale^2/4))=z*z := by dsimp only [z]; rw [←exp_add]; congr 1; ring
  have lowπ : (3.141592:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2
  have coeff8 : sqrt 8*8/(2*π^2*thresholdScale^2) ≤ 0.000642 := by
    rw [div_le_iff₀ (by dsimp [thresholdScale]; positivity)]
    have rt : sqrt 8≤2.829 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    dsimp only [thresholdScale]; linarith only [rt,lowπ]
  have coeff4 : sqrt 4*4/(2*π^2*thresholdScale^2) ≤ 0.000227 := by
    rw [div_le_iff₀ (by dsimp [thresholdScale]; positivity)]
    have rt : sqrt 4≤2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    dsimp only [thresholdScale]; linarith only [rt,lowπ]
  have first := mul_le_mul coeff4 (mul_le_mul scaled tiny zpos (by norm_num))
    (mul_nonneg (mul_nonneg rp.le zpos) zpos) (by norm_num)
  have second := mul_le_mul coeff8 scaled (mul_nonneg rp.le zpos) (by norm_num)
  rw [d4,←mul_assoc R z]
  change _ + _*(R*z) < _
  exact (add_le_add first second).trans_lt (by norm_num)


/-- The conductor-four and conductor-eight signs multiply the same Jacobi symbol. -/
noncomputable def sign (eight : Bool) (n : ℕ) : ℝ :=
  if eight then (ZMod.χ₈' n : ℤ) else (ZMod.χ₄ n : ℤ)

noncomputable def character (N : ℕ) (eight : Bool) (n : ℕ) : ℝ := (jacobiSym n N : ℝ)*sign eight n

private theorem character_bound (N : ℕ) (eight : Bool) (n : ℕ) : |character N eight n|≤1 := by
  have j : |(jacobiSym n N : ℝ)|≤1 := by
    rcases jacobiSym.trichotomy n N with h|h|h <;> rw [h] <;> norm_num
  have b : |sign eight n|≤1 := by
    cases eight <;> simp only [sign,Bool.false_eq_true,if_false,if_true,
      ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight] <;>
      split_ifs <;> norm_num
  simpa [character,abs_mul] using mul_le_mul j b (abs_nonneg _) (by norm_num)

/-- Cohen's classical smoothed formulas for the two actual field class numbers,
already restricted to positive odd indices because both discriminants are even. -/
structure SmoothInput (N : ℕ) : Prop where
  four : HasSum (term (character N false) (4*(N:ℝ))) (QuadraticClassEight.classNumber false N:ℝ)
  eight : HasSum (term (character N true) (8*(N:ℝ))) (QuadraticClassEight.classNumber true N:ℝ)

/-- Group both kernels before multiplying by the single odd Jacobi symbol. -/
noncomputable def pairedTerm (N j : ℕ) : ℝ :=
  let n := 2*j+1
  (jacobiSym n N : ℝ) *
    (sign false n * kernel (4*(N:ℝ)) (n:ℝ) + sign true n * kernel (8*(N:ℝ)) (n:ℝ))

private theorem paired_eq (N j : ℕ) : pairedTerm N j =
    term (character N false) (4*(N:ℝ)) j + term (character N true) (8*(N:ℝ)) j := by
  unfold pairedTerm term character
  push_cast
  ring

/-- Combined exact-real finite sum, with the tails of both weighted series
accounted for using their respective conductors. -/
theorem class_error {N : ℕ} (wide : 2^2047≤N) (cap : N<2^2048) (smooth : SmoothInput N) :
    |(∑ j∈range (terms N), pairedTerm N j) -
      ((QuadraticClassEight.classNumber false N:ℝ)+QuadraticClassEight.classNumber true N)| < 1.99 := by
  let K := terms N
  let X := thresholdScale*sqrt (N:ℝ)
  have rp : 0<sqrt (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ)<5000000) (root_bounds wide cap).1
  have xp : 0<X := mul_pos (by norm_num [thresholdScale]) rp
  have np : 0<(N:ℝ) := (sqrt_pos.mp rp)
  have start : X+1≤2*(K:ℝ) := (cutoff wide cap).1
  let f := term (character N false) (4*(N:ℝ))
  let g := term (character N true) (8*(N:ℝ))
  have left := (smooth.four.summable.sum_add_tsum_nat_add K).trans smooth.four.tsum_eq
  have right := (smooth.eight.summable.sum_add_tsum_nat_add K).trans smooth.eight.tsum_eq
  have bdF := odd_tail (d:=4*(N:ℝ)) (by positivity) xp K start _ (character_bound N false)
  have bdG := odd_tail (d:=8*(N:ℝ)) (by positivity) xp K start _ (character_bound N true)
  rw [sum_congr rfl (fun j _ => paired_eq N j),sum_add_distrib,←left,←right]
  change |((∑ j∈range K,f j)+(∑ j∈range K,g j))-
    (((∑ j∈range K,f j)+∑' j,f (j+K))+((∑ j∈range K,g j)+∑' j,g (j+K)))| < _
  rw [show ((∑ j∈range K,f j)+(∑ j∈range K,g j))-
    (((∑ j∈range K,f j)+∑' j,f (j+K))+((∑ j∈range K,g j)+∑' j,g (j+K))) =
    -((∑' j,f (j+K))+(∑' j,g (j+K))) by ring,abs_neg]
  exact ((abs_add_le ..).trans (add_le_add bdF bdG)).trans_lt (both_errors wide cap)

/-- Error budget for numerical evaluation. Each certified absolute term
error includes uncertainty in the input to both kernels. The reported sum
may also have a final absolute accumulation error of up to 1/256. -/
theorem rounded_eighth {N : ℕ} (wide : 2^2047≤N) (cap : N<2^2048)
    (one : N%8=1) (sf : Squarefree N) (smooth : SmoothInput N)
    (periods : EighthClassNumberTransform.PeriodInput N
      (QuadraticClassEight.classNumber false N) (QuadraticClassEight.classNumber true N))
    (g : ℕ → ℝ) (each : ∀ j<terms N, |g j-pairedTerm N j|≤1/2^1036)
    (obs : ℝ) (acc : |obs-(∑ j∈range (terms N),g j)|≤1/256) :
    ⌊(obs+2)/4⌋=EighthClassNumberTransform.eighth N := by
  have many : (terms N:ℝ) ≤ 22*2^1024 := by
    have le := (cutoff wide cap).2
    have root := (root_bounds wide cap).2
    linarith only [le,root]
  have approx : |(∑ j∈range (terms N),g j)-(∑ j∈range (terms N),pairedTerm N j)| ≤
      22*(2:ℝ)^1024*(1/2^1036) := by
    rw [←sum_sub_distrib]
    have h := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=range (terms N))
      (fun j hj => each j (mem_range.mp hj)))
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right many (by positivity))
  have inputs := EighthClassNumberTransform.from_periods
    ((by decide +kernel : 1<2^2047).trans_le wide) one sf periods
  have hcast : (QuadraticClassEight.classNumber false N:ℝ)+QuadraticClassEight.classNumber true N =
      4*(EighthClassNumberTransform.eighth N:ℝ) := by exact_mod_cast inputs
  have analytic := class_error wide cap smooth
  rw [hcast] at analytic
  obtain ⟨al,au⟩ := abs_lt.mp analytic
  obtain ⟨rl,ru⟩ := abs_le.mp approx
  obtain ⟨sl,su⟩ := abs_le.mp acc
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num1 at rl ru ⊢ <;> linarith


end
end PrimeFactors.SmoothedClassNumberTail
