import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-! When a character takes opposite signs at the two prime factors, its change
of level has one simple vanishing Euler factor at zero. At one public imaginary
ordinate the correction is a sine of the signed log gap. -/

namespace PrimeFactors.OppositeEulerBoundary

open DirichletCharacter Finset Complex

/-- The factor with character value +1 is listed first. -/
noncomputable def correction (p q : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) * (1 + (q : ℂ) ^ (-s))

private theorem zero_on_level {m l : ℕ} (χ : DirichletCharacter ℂ m)
    (hl : l ∈ m.primeFactors) : χ l = 0 := by
  apply MulChar.map_nonunit
  intro hu
  exact (Nat.prime_of_mem_primeFactors hl).coprime_iff_not_dvd.mp
    ((ZMod.isUnit_iff_coprime ..).mp hu) (Nat.dvd_of_mem_primeFactors hl)

/-- Exact identity for actual Dirichlet L-functions, including their zeros. -/
theorem change_level {m p q : ℕ} [NeZero m] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (nonprincipal : χ ≠ 1)
    (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (plus : χ p = 1) (minus : χ q = -1) (s : ℂ) :
    LFunction (changeLevel (show m ∣ m*(p*q) from dvd_mul_right ..) χ) s =
      LFunction χ s * correction p q s := by
  have separate : Disjoint m.primeFactors ({p,q} : Finset ℕ) := by
    refine Finset.disjoint_left.mpr ?_
    intro l hl h
    have hz := zero_on_level χ hl
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · simp [plus] at hz
    · simp [minus] at hz
  have factors : (m*(p*q)).primeFactors = m.primeFactors ∪ {p,q} := by
    rw [Nat.primeFactors_mul (NeZero.ne m) (mul_ne_zero hp.ne_zero hq.ne_zero),
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext l; simp [or_assoc, or_left_comm, or_comm]
  rw [LFunction_changeLevel _ _ (.inl nonprincipal), factors, Finset.prod_union separate,
    Finset.prod_eq_one (fun l hl => by rw [zero_on_level χ hl]; simp)]
  simp [correction, plus, minus, different]

/-- The infinitesimal reading labels one individual prime. -/
theorem correction_derivative {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (correction p q) (2 * Complex.log p) 0 := by
  have dp := (hasDerivAt_id (0:ℂ)).neg.const_cpow (c := (p:ℂ))
    (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))
  have dq := (hasDerivAt_id (0:ℂ)).neg.const_cpow (c := (q:ℂ))
    (Or.inl (Nat.cast_ne_zero.mpr hq.ne'))
  unfold correction
  simpa [one_add_one_eq_two, mul_comm] using ((hasDerivAt_const (0:ℂ) 1).sub dp).mul
    ((hasDerivAt_const (0:ℂ) 1).add dq)

/-- The derivative of the induced L-function directly encodes the prime if the
base value at zero is nonzero. No quotient at zero is used. -/
theorem induced_derivative {m p q : ℕ} [NeZero m] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (nonprincipal : χ ≠ 1)
    (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (plus : χ p = 1) (minus : χ q = -1) :
    HasDerivAt (LFunction (changeLevel (show m ∣ m*(p*q) from dvd_mul_right ..) χ))
      (LFunction χ 0 * (2 * Complex.log p)) 0 := by
  have h := (differentiableAt_LFunction χ 0 (.inr nonprincipal)).hasDerivAt.mul
    (correction_derivative hp.pos hq.pos)
  rw [funext (change_level χ nonprincipal hp hq different plus minus)]
  simpa [correction, mul_comm] using h

/-- Frequency determined by the public product alone. -/
noncomputable def frequency (N : ℕ) : ℝ := 2 * Real.pi / Real.log N

private theorem phase {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (p : ℂ)^(-((t : ℂ)*I)) = Complex.exp (-((t*Real.log p : ℝ) : ℂ)*I) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne'),
    ← Complex.natCast_log, Complex.ofReal_mul]
  congr 1
  ring

/-- At the public endpoint the sign of the imaginary reading identifies on
which side of the geometric mean the +1 prime lies. -/
theorem endpoint {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    correction p q ((frequency (p*q) : ℂ)*I) =
      2 * (Real.sin (frequency (p*q) * Real.log p) : ℂ) * I := by
  let t := frequency (p*q)
  have pl : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have ql : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have lg : 0 < Real.log ((p*q:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (Nat.one_lt_mul_iff.mpr ⟨by omega,by omega,Or.inl hp⟩ : 1<p*q))
  have hsum : t * Real.log p + t * Real.log q = 2*Real.pi := by
    rw [← mul_add, ← Real.log_mul pl.ne' ql.ne', ← Nat.cast_mul]
    exact div_mul_cancel₀ _ lg.ne'
  have conjPhase : Complex.exp (-((t*Real.log q : ℝ):ℂ)*I) =
      Complex.exp (((t*Real.log p : ℝ):ℂ)*I) := by
    have eq : -((t*Real.log q : ℝ):ℂ)*I =
        ((t*Real.log p : ℝ):ℂ)*I - 2*Real.pi*I := by
      have hh := congrArg (fun x : ℝ => (x:ℂ)) hsum
      push_cast at hh ⊢
      linear_combination -I*hh
    rw [eq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  change (1-(p:ℂ)^(-((t:ℂ)*I)))*(1+(q:ℂ)^(-((t:ℂ)*I)))=_
  rw [phase (by omega : 0<p), phase (by omega : 0<q), conjPhase]
  change _ = 2 * (Real.sin (t*Real.log p) : ℂ) * I
  generalize (t*Real.log p : ℝ) = x
  rw [neg_mul, Complex.exp_neg]
  have e := Complex.exp_ne_zero ((x:ℂ)*I)
  have trig := Complex.exp_mul_I (x:ℂ)
  have reverse := Complex.exp_mul_I (-(x:ℂ))
  rw [neg_mul, Complex.exp_neg, Complex.cos_neg, Complex.sin_neg] at reverse
  rw [Complex.ofReal_sin]
  calc
    _ = Complex.exp ((x:ℂ)*I) - (Complex.exp ((x:ℂ)*I))⁻¹ := by field_simp; ring
    _ = _ := by linear_combination trig - reverse

/-- For a primitive real character the denominator has no zero at a nonzero
imaginary ordinate. This uses the functional equation and nonvanishing on
the line of real part one. -/
theorem boundary_nonzero {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ) {t : ℝ} (ht : t ≠ 0) :
    LFunction χ ((t:ℂ)*I) ≠ 0 := by
  let z : ℂ := (t:ℂ)*I
  have im : z.im = t := by simp [z]
  have reflectedReal : (1-z).re = 1 := by simp [z]
  have zne : z ≠ 0 := by intro h; exact ht (by simpa [im] using congrArg Complex.im h)
  have notOne : 1-z ≠ 1 := by intro h; exact zne (by linear_combination -h)
  have notZero : 1-z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [reflectedReal] at this
  have gnz {v : ℂ} (hv : v.im ≠ 0) : Gammaℝ v ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hv (by simp [hk])
  have gamma : gammaFactor χ z ≠ 0 := by
    rcases χ.even_or_odd with h|h
    · rw [h.gammaFactor_def]; exact gnz (im ▸ ht)
    · rw [h.gammaFactor_def]; exact gnz (by simpa [im] using ht)
  intro h
  change LFunction χ z = 0 at h
  rw [LFunction_eq_completed_div_gammaFactor χ z (.inl zne)] at h
  have hc := (div_eq_zero_iff.mp h).resolve_right gamma
  have eq := primitive.completedLFunction_one_sub z
  rw [realCharacter, hc, mul_zero] at eq
  apply LFunction_ne_zero_of_re_eq_one χ reflectedReal (.inr notOne)
  rw [LFunction_eq_completed_div_gammaFactor χ _ (.inl notZero),eq,zero_div]

/-- Observable signed half log gap. The +1 prime can be either factor. -/
theorem endpoint_log_gap {p q : ℕ} (hp : 1<p) (hq : 1<q) :
    correction p q ((frequency (p*q):ℂ)*I) =
      2 * (Real.sin (frequency (p*q)*((Real.log q-Real.log p)/2)) : ℂ)*I := by
  rw [endpoint hp hq]
  have pl : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have ql : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have lg : 0 < Real.log ((p*q:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (Nat.one_lt_mul_iff.mpr ⟨by omega,by omega,Or.inl hp⟩ : 1<p*q))
  have hs : frequency (p*q) * (Real.log p + Real.log q) = 2*Real.pi := by
    rw [← Real.log_mul pl.ne' ql.ne', ← Nat.cast_mul]
    exact div_mul_cancel₀ _ lg.ne'
  rw [show frequency (p*q)*Real.log p = Real.pi-frequency (p*q)*((Real.log q-Real.log p)/2) by
    linarith only [show frequency (p*q)*Real.log p + frequency (p*q)*Real.log q = 2*Real.pi by
      rwa [mul_add] at hs], Real.sin_pi_sub]

/-- The arithmetic gap is a hyperbolic sine of the same signed log gap. -/
theorem gap_sinh {p q : ℕ} (pp : 0 < p) (qp : 0 < q) :
    2*Real.sqrt (p*q:ℕ)*Real.sinh ((Real.log q-Real.log p)/2) = (q:ℝ)-p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast pp
  have hq : 0 < (q:ℝ) := by exact_mod_cast qp
  let s := Real.sqrt (p*q : ℕ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pp qp)
  have sq : s^2 = (p:ℝ)*q := by dsimp [s]; rw [Real.sq_sqrt (by positivity), Nat.cast_mul]
  have h : (Real.log q-Real.log p)/2 = Real.log ((q:ℝ)/s) := by
    rw [Real.log_div hq.ne' hs.ne']
    dsimp only [s]; rw [Real.log_sqrt (by positivity), Nat.cast_mul, Real.log_mul hp.ne' hq.ne']
    ring
  rw [h, Real.sinh_log (div_pos hq hs)]
  change 2*s*(((q:ℝ)/s - ((q:ℝ)/s)⁻¹)/2) = _
  field_simp
  nlinarith

/-- The factor-ratio promise is precisely the range used for the magnitude
of the log half gap in the conditioning proof. -/
theorem balanced_phase {p q : ℕ} (pPos : 0<p) (order : p≤q) (balance : q≤2*p) :
    (Real.log q-Real.log p)/2 ∈ Set.Icc 0 (Real.log 2/2) := by
  have hp : (0:ℝ)<p := by exact_mod_cast pPos
  have hq : (0:ℝ)<q := by exact_mod_cast pPos.trans_le order
  have lo : Real.log p ≤ Real.log q := Real.log_le_log hp (by exact_mod_cast order)
  have hi : Real.log q ≤ Real.log (2*(p:ℝ)) := Real.log_le_log hq (by exact_mod_cast balance)
  rw [Real.log_mul (by norm_num) hp.ne'] at hi
  constructor <;> linarith

/-- Two allowed log gaps. For fixed N, multiplying the left by its square
root converts the sinh difference into the integer gap difference. -/
theorem condition {t x y : ℝ} (positive : 0<t) (small : t≤1)
    (xrange : x ∈ Set.Icc 0 (Real.log 2/2)) (yrange : y ∈ Set.Icc 0 (Real.log 2/2)) :
    t*|Real.sinh x-Real.sinh y| ≤ 2*|Real.sin (t*x)-Real.sin (t*y)| := by
  wlog order : x≤y generalizing x y
  · rw [abs_sub_comm (Real.sinh x), abs_sub_comm (Real.sin (t*x))]
    exact this yrange xrange (le_of_not_ge order)
  have bound {z : ℝ} (hz : z ∈ Set.Icc 0 (Real.log 2/2)) :
      Real.cosh z ≤ 2*Real.cos (t*z) := by
    have low := Real.log_pos (by norm_num : (1:ℝ)<2)
    have cz : Real.cosh z ≤ Real.cosh (Real.log 2) := Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg hz.1,abs_of_pos low]; linarith [hz.2])
    rw [Real.cosh_log (by norm_num : (0:ℝ)<2)] at cz
    have tz := mul_nonneg positive.le hz.1
    have lt : t*z≤Real.pi/6 := by
      have := mul_le_mul_of_nonneg_right small hz.1
      linarith [hz.2,Real.log_two_lt_d9, Real.pi_gt_three]
    have cc := Real.cos_le_cos_of_nonneg_of_le_pi tz (by linarith [Real.pi_pos] : Real.pi/6≤Real.pi) lt
    rw [Real.cos_pi_div_six] at cc
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg (3:ℝ)]
  have mono : MonotoneOn (fun z : ℝ => 2*Real.sin (t*z) - t*Real.sinh z)
      (Set.Icc 0 (Real.log 2/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun z => 2*(Real.cos (t*z)*t) - t*Real.cosh z) (convex_Icc _ _) (by fun_prop)
    · intro z _
      have dz := (hasDerivAt_id z).const_mul t
      simpa using (((Real.hasDerivAt_sin _).comp z dz).const_mul 2 |>.sub
        ((Real.hasDerivAt_sinh z).const_mul t)).hasDerivWithinAt
    · intro z hz
      nlinarith [mul_le_mul_of_nonneg_left (bound (interior_subset hz)) positive.le]
  have sinhOrder := Real.sinh_le_sinh.mpr order
  have hm := mono xrange yrange order
  dsimp at hm
  have sinOrder : Real.sin (t*x) ≤ Real.sin (t*y) := by
    linarith [mul_le_mul_of_nonneg_left sinhOrder positive.le]
  rw [abs_of_nonpos (sub_nonpos.mpr sinhOrder), abs_of_nonpos (sub_nonpos.mpr sinOrder)]
  linarith

/-- Uniform recovery precision for an even integer gap. Any two allowed phase
candidates consistent with the reading to this accuracy have the same gap. -/
theorem unique_even_gap {t radius x y reading : ℝ} {a b : ℤ}
    (positive : 0<t) (small : t≤1) (rpos : 0<radius)
    (xr : x ∈ Set.Icc 0 (Real.log 2/2)) (yr : y ∈ Set.Icc 0 (Real.log 2/2))
    (xa : radius*Real.sinh x = (a:ℝ)) (yb : radius*Real.sinh y = (b:ℝ))
    (ex : |2*Real.sin (t*x)-reading| < t/(2*radius))
    (ey : |2*Real.sin (t*y)-reading| < t/(2*radius)) : a=b := by
  have hc := condition positive small xr yr
  have hs := abs_sub_le (2*Real.sin (t*x)) reading (2*Real.sin (t*y))
  rw [abs_sub_comm reading] at hs
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hs
  have hphase : t*|Real.sinh x-Real.sinh y| < t/radius := by
    have := add_lt_add ex ey
    rw [show t/(2*radius)+t/(2*radius)=t/radius by ring] at this
    exact hc.trans_lt (hs.trans_lt this)
  have hh := (lt_div_iff₀ rpos).mp hphase
  have h1 : radius*|Real.sinh x-Real.sinh y| < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h positive.le]
  rw [← abs_of_pos rpos, ← abs_mul, mul_sub, xa,yb] at h1
  have hz : |a-b|<(1:ℤ) := by exact_mod_cast h1
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  omega

/-- At every 2048-bit input this fixed absolute precision suffices for the
preceding uniqueness theorem. The factor of two for even gaps is included. -/
theorem full_width_precision {N : ℕ} (size : 2^2047≤N) (cap : N<2^2048) :
    0 < frequency N ∧ frequency N ≤ 1 ∧
      1/(2:ℝ)^1033 < frequency N/(2*Real.sqrt N) := by
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have lo : Real.log ((2:ℝ)^2047) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast size)
  have hi : Real.log N < Real.log ((2:ℝ)^2048) :=
    Real.log_lt_log (by linarith) (by exact_mod_cast cap)
  rw [Real.log_pow] at lo hi
  norm_num only [Nat.cast_ofNat] at lo hi
  have hlog := Real.log_pos hn
  have ht : 1/256 < frequency N := (lt_div_iff₀ hlog).mpr (by
    linarith [Real.pi_gt_three, Real.log_two_lt_d9])
  refine ⟨by linarith, (div_le_iff₀ hlog).mpr (by linarith [Real.pi_lt_four, Real.log_two_gt_d9]), ?_⟩
  have pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have radius : Real.sqrt N < (2:ℝ)^1024 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    convert (show (N:ℝ)<2^2048 by exact_mod_cast cap) using 1
    ring
  apply (lt_div_iff₀ (by positivity : 0<2*Real.sqrt N)).mpr
  calc
    1/(2:ℝ)^1033*(2*Real.sqrt N) < 1/(2:ℝ)^1033*(2*2^1024) := by gcongr
    _ = 1/256 := by norm_num
    _ < _ := ht

/-- Read the signed phase directly from the quotient of the two L-values. -/
theorem observed {m p q : ℕ} [NeZero m] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    (nonprincipal : χ ≠ 1) (hp : p.Prime) (hq : q.Prime) (different : p≠q)
    (plus : χ p = 1) (minus : χ q = -1) :
    let t := frequency (p*q)
    LFunction (changeLevel (show m ∣ m*(p*q) from dvd_mul_right ..) χ) ((t:ℂ)*I) /
      LFunction χ ((t:ℂ)*I) = 2*(Real.sin (t*((Real.log q-Real.log p)/2)) : ℂ)*I := by
  dsimp only
  have ht : 0 < frequency (p*q) := div_pos (by positivity) (Real.log_pos
    (by exact_mod_cast (Nat.one_lt_mul_iff.mpr ⟨hp.pos,hq.pos,Or.inl hp.one_lt⟩ : 1<p*q)))
  rw [change_level χ nonprincipal hp hq different plus minus, mul_div_cancel_left₀ _
    (boundary_nonzero χ primitive realCharacter ht.ne'), endpoint_log_gap hp.one_lt hq.one_lt]

private noncomputable def phasor (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*I)

private theorem phasor_lipschitz (x y : ℝ) : ‖phasor x-phasor y‖ ≤ |x-y| := by
  simpa [phasor, dist_eq_norm, circleMap, Real.norm_eq_abs] using
    (lipschitzWith_circleMap 0 1).dist_le_mul x y

private theorem phasor_product (x y : ℝ) : phasor x*phasor y=phasor (x+y) := by
  simp only [phasor, ← Complex.exp_add, Complex.ofReal_add, add_mul]

/-- At fixed public log center h and specified local character values u,v,
the response to a hypothetical log half gap x is the actual two-factor
Euler expression. The signs remain fixed when comparing two gaps. -/
noncomputable def response (u v : ℂ) (h t x : ℝ) : ℂ :=
  (1-u*phasor (-t*(h-x)))*(1-v*phasor (-t*(h+x)))

/-- Every sample in the band has the same upper sensitivity bound, for any
fixed local character labels of magnitude at most one. -/
theorem band_sensitivity {u v : ℂ} {h t T x y : ℝ}
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (band : |t|≤T) :
    ‖response u v h t x - response u v h t y‖ ≤ 2*T*|x-y| := by
  have expand (w : ℝ) : response u v h t w = 1 + u*v*phasor (-2*t*h)
      - u*phasor (-t*(h-w)) - v*phasor (-t*(h+w)) := by
    rw [show -2*t*h = -t*(h-w) + -t*(h+w) by ring, ← phasor_product, response]
    ring
  have eq : response u v h t x - response u v h t y =
      u*(phasor (-t*(h-y)) - phasor (-t*(h-x))) +
      v*(phasor (-t*(h+y)) - phasor (-t*(h+x))) := by rw [expand,expand]; ring
  have h₁ := phasor_lipschitz (-t*(h-y)) (-t*(h-x))
  have h₂ := phasor_lipschitz (-t*(h+y)) (-t*(h+x))
  rw [show -t*(h-y) - -t*(h-x) = -t*(x-y) by ring,abs_mul,abs_neg] at h₁
  rw [show -t*(h+y) - -t*(h+x) = t*(x-y) by ring,abs_mul] at h₂
  rw [eq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ |t| * |x-y| + |t| * |x-y| := by
      rw [norm_mul,norm_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (by simpa using h₁))
        ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (by simpa using h₂))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right band (abs_nonneg (x-y))]

/-- Coordinatewise adversarial error permits a single transcript for both
hypothetical gaps at every frequency in a menu, with the same sign pair per
coordinate. This is a conditioning statement for the continuous model. -/
theorem menu_midpoint {ι : Type*} (u v : ι → ℂ) (t : ι → ℝ) (h T x y : ℝ)
    (hu : ∀ i, ‖u i‖≤1) (hv : ∀ i, ‖v i‖≤1) (band : ∀ i, |t i|≤T) :
    ∃ transcript : ι → ℂ, ∀ i,
      ‖response (u i) (v i) h (t i) x - transcript i‖ ≤ T*|x-y| ∧
      ‖response (u i) (v i) h (t i) y - transcript i‖ ≤ T*|x-y| := by
  refine ⟨fun i => (response (u i) (v i) h (t i) x +
    response (u i) (v i) h (t i) y)/2, ?_⟩
  intro i
  dsimp only
  have hh := band_sensitivity (x:=x) (y:=y) (h:=h) (hu i) (hv i) (band i)
  generalize response (u i) (v i) h (t i) x = a at hh ⊢
  generalize response (u i) (v i) h (t i) y = b at hh ⊢
  rw [show a-(a+b)/2=(a-b)/2 by ring, show b-(a+b)/2= -((a-b)/2) by ring,
    norm_neg, norm_div]
  norm_num only [Complex.norm_ofNat]
  constructor <;> linarith

/-- An odd primitive nonprincipal real character gives a nonzero normalizing
value for the derivative readout. -/
theorem at_zero_nonzero {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    (oddCharacter : χ.Odd) (nonprincipal : χ ≠ 1) : LFunction χ 0 ≠ 0 := by
  have level : m≠1 := nonprincipal ∘ level_one' _
  intro h
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (.inr level),
    oddCharacter.gammaFactor_def, zero_add, Gammaℝ_one,div_one] at h
  have eq := primitive.completedLFunction_one_sub 0
  rw [sub_zero,realCharacter,h,mul_zero] at eq
  apply LFunction_apply_one_ne_zero nonprincipal
  rw [LFunction_eq_completed_div_gammaFactor χ 1 (.inr level),eq,zero_div]

/-- Exact arithmetic control for the finite experiment and its Fermat baseline. -/
theorem control : Nat.Prime 79 ∧ Nat.Prime 137 ∧ 79*137=10823 ∧
    104^2<10823 ∧ 10823<105^2 ∧ 108^2-10823=29^2 ∧
    14^2<105^2-10823 ∧ 105^2-10823<15^2 ∧
    20^2<106^2-10823 ∧ 106^2-10823<21^2 ∧
    25^2<107^2-10823 ∧ 107^2-10823<26^2 := by norm_num

end PrimeFactors.OppositeEulerBoundary
