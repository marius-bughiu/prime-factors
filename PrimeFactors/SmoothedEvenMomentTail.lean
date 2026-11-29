import PrimeFactors.SmoothedClassNumberTail

/-! # Gaussian truncation of seven negative even special values

We use the odd-character approximate functional equation with root number +1
as an explicit analytic input (Johansson, equation (2), https://arxiv.org/abs/2110.10583).
Only the truncation, numerical error budget and integer rounding are asserted here. -/

namespace PrimeFactors.SmoothedEvenMomentTail

open Finset Real Set MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 4096

/-- In the odd theta transform the negative half-power is written with a square root. -/
def integrand (r : ℕ) (x t : ℝ) := exp (-x*t) * (t^r + (t^r*sqrt t)⁻¹)

def tailIntegral (r : ℕ) (x : ℝ) := ∫ t : ℝ in Ioi 1, integrand r x t

private theorem integrand_nonneg (r : ℕ) (x : ℝ) {t : ℝ} (one : 1<t) :
    0 ≤ integrand r x t := by
  unfold integrand
  have tpos : 0<t := by linarith
  positivity

/-- Each displayed integral is absolutely convergent, including the early
indices where a tail estimate by an exponential tangent is unavailable. -/
theorem integrable {x : ℝ} (xp : 0<x) (r : ℕ) : IntegrableOn (integrand r x) (Ioi 1) := by
  have moment : IntegrableOn (fun t : ℝ => t^r*exp (-x*t)) (Ioi 1) := by
    have all := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(r:ℝ))
      (by have := Nat.cast_nonneg (α:=ℝ) r; linarith) (le_refl _) xp
    have rest := all.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
    simpa only [Real.rpow_one,Real.rpow_natCast] using rest
  have dec := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr xp) 1
  have measurable : Measurable (integrand r x) := by unfold integrand; fun_prop
  apply (moment.add dec).mono' measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (integrand_nonneg _ _ ht)]
  have one : 1≤t := (show 1<t from ht).le
  have inv : (t^r*sqrt t)⁻¹≤1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_sqrt.mpr one))
  change exp (-x*t)*(t^r+_) ≤ t^r*exp (-x*t)+exp (-x*t)
  nlinarith only [mul_le_mul_of_nonneg_left inv (exp_pos (-x*t)).le]

/-- For x≥2r, the shifted exponential majorizes both real powers on [1,∞). -/
theorem integral_bound {r : ℕ} {x : ℝ} (xp : 0<x) (large : 2*(r:ℝ)≤x) :
    0≤tailIntegral r x ∧ tailIntegral r x ≤ 4*exp (-x)/x := by
  have gap : (r:ℝ)-x<0 := by have := Nat.cast_nonneg (α:=ℝ) r; linarith
  let A := 2*exp (-(r:ℝ))
  let f (t : ℝ) := A*exp (((r:ℝ)-x)*t)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi 1)] integrand r x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
    exact integrand_nonneg _ _ ht
  have comp : integrand r x ≤ᵐ[volume.restrict (Ioi 1)] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
    have ht' : 1≤t := (show 1<t from ht).le
    have tp : 0≤t := by linarith
    have hpow : t^r ≤ exp ((r:ℝ)*(t-1)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ tp (by linarith only [add_one_le_exp (t-1)]) r
    have inv : (t^r*sqrt t)⁻¹≤1 := inv_le_one_of_one_le₀
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht') ((one_le_sqrt).mpr ht'))
    have coef := add_le_add hpow (inv.trans ((one_le_pow₀ ht').trans hpow))
    apply (mul_le_mul_of_nonneg_left coef (exp_pos _).le).trans_eq
    dsimp [f,A]
    rw [←two_mul,←mul_assoc, mul_comm (exp _) 2, mul_assoc, ←exp_add, mul_assoc,←exp_add]
    congr 2
    ring
  have ext := (integrableOn_exp_mul_Ioi gap 1).const_mul A
  have bound := integral_mono_of_nonneg nonneg ext comp
  refine ⟨integral_nonneg_of_ae nonneg,?_⟩
  change tailIntegral r x ≤ ∫ t : ℝ in Ioi 1,A*exp (((r:ℝ)-x)*t) at bound
  rw [integral_const_mul,integral_exp_mul_Ioi gap] at bound
  have eq : A*(-exp (((r:ℝ)-x)*1)/((r:ℝ)-x)) = 2*exp (-x)/(x-r) := by
    dsimp [A]
    rw [mul_one,show (r:ℝ)-x=(r:ℝ)+(-x) by ring,exp_add]
    rw [exp_neg (r:ℝ)]
    field_simp [show (r:ℝ)+ -x ≠0 by linarith,show x-(r:ℝ) ≠0 by linarith]
    ring
  apply bound.trans
  rw [eq,div_le_div_iff₀ (by linarith) xp]
  nlinarith only [mul_nonneg (exp_pos (-x)).le (sub_nonneg.mpr large)]

/-- Rational factorial coefficient in the completed odd-character equation. -/
def coeff (r : ℕ) : ℝ := (-1:ℝ)^r * (2*r).factorial / (4^r * r.factorial * π^r)

def kernel (d : ℝ) (r : ℕ) (n : ℝ) :=
  coeff r * d^r / sqrt d * n * tailIntegral r (π*n^2/d)

def term (d : ℝ) (r : ℕ) (χ : ℕ → ℝ) (j : ℕ) := χ (2*j+1)*kernel d r (2*(j:ℝ)+1)

private theorem coeff_bound {r : ℕ} (limited : r≤6) : |coeff r| ≤ (12:ℕ).factorial := by
  have den : 1≤(4:ℝ)^r * r.factorial * π^r := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast r.factorial_pos))
    (one_le_pow₀ (by linarith only [pi_gt_three]))
  have fac : ((2*r).factorial:ℝ)≤(12:ℕ).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : 2*r≤12)
  rw [coeff,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (show 0≤((2*r).factorial:ℝ) by positivity), abs_of_nonneg (by linarith)]
  exact (div_le_self (by positivity) den).trans fac

private theorem kernel_major {d n : ℝ} {r : ℕ} (dp : 0<d) (np : 0<n) (low : 2*(r:ℝ)≤π*n^2/d)
    (limited : r≤6) : |kernel d r n| ≤ (4*(12:ℕ).factorial*d^r)*SmoothedClassNumberTail.kernel d n := by
  have sp := sqrt_pos.mpr dp
  have xp : 0<π*n^2/d := by positivity
  obtain ⟨ip,ib⟩ := integral_bound xp low
  have lowK : sqrt d/(π*n)*exp (-(π*n^2/d)) ≤ SmoothedClassNumberTail.kernel d n := by
    unfold SmoothedClassNumberTail.kernel SmoothedClassNumberTail.erfc
    have h : 0≤(2/sqrt π)*(∫ t : ℝ in Ioi (n*sqrt π/sqrt d), exp (-(t^2))) := by
      apply mul_nonneg (by positivity)
      exact integral_nonneg fun t => (exp_pos _).le
    linarith
  have c := coeff_bound limited
  rw [kernel,abs_mul,abs_mul,abs_div,abs_mul,abs_of_nonneg (pow_nonneg dp.le _),
    abs_of_pos sp,abs_of_pos np,abs_of_nonneg ip]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right c (by positivity)) sp.le) np.le) ib ip (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lowK (by positivity))
  apply le_of_eq
  have sq := sq_sqrt dp.le
  field_simp [pi_ne_zero,dp.ne',np.ne',sp.ne']
  ring_nf
  rw [sq_sqrt dp.le]
  ring

/-- The unnormalized tail bound retains the sharper Gaussian at its actual conductor. -/
def error (d X : ℝ) (r : ℕ) := (4*(12:ℕ).factorial*d^r)*SmoothedClassNumberTail.error d X

private theorem base_kernel_pos {d n : ℝ} (dp : 0<d) (np : 0<n) :
    0<SmoothedClassNumberTail.kernel d n := by
  unfold SmoothedClassNumberTail.kernel SmoothedClassNumberTail.erfc
  have pos : 0 < sqrt d/(π*n)*exp (-(π*n^2/d)) := by positivity
  have er : 0≤∫ t : ℝ in Ioi (n*sqrt π/sqrt d),exp (-(t^2)) := integral_nonneg (fun _ => (exp_pos _).le)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) er) pos

/-- Reduce the weighted high-order Gaussian tail to the existing odd-index
bound. The normalized weights are only used in this comparison. -/
theorem odd_tail {d X : ℝ} (dp : 0<d) (xp : 0<X) {r : ℕ} (limited : r≤6)
    (low : 2*(r:ℝ)≤π*X^2/d) (K : ℕ) (start : X+1≤2*(K:ℝ))
    (χ : ℕ → ℝ) (unit : ∀ n, |χ n|≤1) :
    |∑' j : ℕ,term d r χ (j+K)| ≤ error d X r := by
  let B : ℝ := 4*(12:ℕ).factorial*d^r
  let base := SmoothedClassNumberTail.kernel d
  have bp : 0<B := by dsimp [B]; positivity
  let c (n : ℕ) : ℝ := if X≤(n:ℝ) then χ n*kernel d r n/(B*base n) else 0
  have bounded (n : ℕ) : |c n|≤1 := by
    dsimp only [c]
    split
    · rename_i le
      have np := xp.trans_le le
      have mag := kernel_major dp np (low.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le le 2) pi_pos.le) dp.le)) limited
      rw [abs_div,abs_mul,abs_of_pos (mul_pos bp (base_kernel_pos dp np)),div_le_one (mul_pos bp (base_kernel_pos dp np))]
      exact (mul_le_mul_of_nonneg_right (unit n) (abs_nonneg _)).trans ((one_mul _).le.trans mag)
    · norm_num
  have eq (j : ℕ) : term d r χ (j+K)=B*SmoothedClassNumberTail.term c d (j+K) := by
    let n := 2*(j+K)+1
    have cast : (n:ℝ)=2*((j:ℝ)+K)+1 := by dsimp [n]; push_cast; ring
    have nx : X≤(n:ℝ) := by rw [cast]; have := Nat.cast_nonneg (α:=ℝ) j; linarith
    change χ n*kernel d r (2*((j+K:ℕ):ℝ)+1)=B*(c n*base (2*((j+K:ℕ):ℝ)+1))
    rw [Nat.cast_add,←cast,show c n=χ n*kernel d r n/(B*base n) by simp only [c,if_pos nx]]
    have nz : base n≠0 := (base_kernel_pos dp (xp.trans_le nx)).ne'
    field_simp [bp.ne',nz]
    ring
  simp_rw [eq,tsum_mul_left,abs_mul,abs_of_pos bp]
  exact mul_le_mul_of_nonneg_left (SmoothedClassNumberTail.odd_tail dp xp K start c bounded) bp.le

private theorem normalized {d : ℝ} (dp : 0<d) :
    SmoothedClassNumberTail.error d (55*sqrt d) ≤ sqrt d*exp (-(π*55^2)) := by
  rw [SmoothedClassNumberTail.error,mul_pow,sq_sqrt dp.le,
    show π*(55^2*d)/d=π*55^2 by field_simp; ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  have one : 1 ≤ 2*π^2*55^2 := by nlinarith only [pi_gt_three,sq_nonneg (π-3)]
  nlinarith only [mul_nonneg (mul_nonneg (sqrt_nonneg d) dp.le) (sub_nonneg.mpr one)]

/-- For a conductor between 1 and 2^2051, 55 square roots of the conductor
in the last index suffice for absolute tail error below 1/4 at all seven orders. -/
theorem full_error {d : ℝ} (one : 1≤d) (cap : d≤2^2051) {r : ℕ} (limited : r≤6) :
    error d (55*sqrt d) r < 1/4 := by
  have dp : 0<d := by linarith
  have dh : d^r≤(2:ℝ)^12306 := calc
    _ ≤ d^6 := pow_le_pow_right₀ one limited
    _ ≤ ((2:ℝ)^2051)^6 := pow_le_pow_left₀ dp.le cap 6
    _ = _ := (pow_mul ..).symm
  have sh : sqrt d ≤ (2:ℝ)^1026 := (sqrt_le_left (by positivity)).mpr
    (cap.trans (by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)))
  have fac : ((12:ℕ).factorial:ℝ) ≤ 2^29 := by norm_num [Nat.factorial]
  have decay : (2:ℝ)^13368 ≤ exp (π*55^2) := calc
    _ = exp ((13368:ℝ)*log 2) := by rw [show (13368:ℝ)=(13368:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [log_two_lt_d9,pi_gt_d2])
  have numerator : (4*((12:ℕ).factorial:ℝ)*d^r)*sqrt d ≤ (2:ℝ)^13363 := calc
    _ ≤ (4*2^29*2^12306)*2^1026 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left fac (by norm_num)) dh
      (pow_nonneg dp.le _) (by positivity)) sh (sqrt_nonneg _) (by positivity)
    _ = _ := by rw [show (4:ℝ)=2^2 by norm_num,←pow_add,←pow_add,←pow_add]
  have final := mul_le_mul_of_nonneg_left (normalized dp) (by positivity : 0≤4*((12:ℕ).factorial:ℝ)*d^r)
  unfold error
  apply lt_of_le_of_lt final
  rw [←mul_assoc,exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  apply lt_of_le_of_lt numerator
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left decay (by norm_num))
  rw [show (13368:ℕ)=13363+5 by decide,pow_add]
  have h : 0<(2:ℝ)^13363 := by positivity
  linarith only [h]

/-- Count of retained positive odd positions for one integer conductor. -/
def terms (d : ℕ) := (55*(d.sqrt+1)+2)/2

theorem cutoff (d : ℕ) : 55*sqrt (d:ℝ)+1≤2*(terms d:ℝ) ∧
    2*(terms d:ℝ)≤55*sqrt (d:ℝ)+57 := by
  have l : (d.sqrt:ℝ)≤sqrt (d:ℝ) := (le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast (show d.sqrt^2≤d by simpa [sq] using Nat.sqrt_le d))
  have h : sqrt (d:ℝ)≤(d.sqrt:ℝ)+1 := (sqrt_le_left (by positivity)).mpr
    (by exact_mod_cast (show d≤(d.sqrt+1)^2 by simpa [sq] using (Nat.lt_succ_sqrt d).le))
  have low : 55*(d.sqrt+1)+1 ≤ 2*terms d := by unfold terms; omega
  have high : 2*terms d ≤ 55*(d.sqrt+1)+2 := by unfold terms; omega
  have lo : 55*((d.sqrt:ℝ)+1)+1 ≤ 2*(terms d:ℝ) := by exact_mod_cast low
  have hi : 2*(terms d:ℝ) ≤ 55*((d.sqrt:ℝ)+1)+2 := by exact_mod_cast high
  constructor <;> linarith

/-- The input is the theta expansion for this (already normalized) value.
The character is evaluated only on positive odd indices. -/
theorem truncated {d : ℕ} (pos : 0<d) (cap : d≤2^2051) {r : ℕ} (limited : r≤6)
    (χ : ℕ → ℝ) (unit : ∀ n, |χ n|≤1) {V : ℝ} (theta : HasSum (term d r χ) V) :
    |(∑ j∈range (terms d),term d r χ j)-V|<1/4 := by
  have dp : 0<(d:ℝ) := by exact_mod_cast pos
  have dp' : 1≤(d:ℝ) := by exact_mod_cast pos
  have sp := sqrt_pos.mpr dp
  have small : 2*(r:ℝ)≤π*(55*sqrt (d:ℝ))^2/d := by
    rw [mul_pow,sq_sqrt dp.le,show π*(55^2*(d:ℝ))/d=π*55^2 by field_simp; ring]
    have lim : (r:ℝ)≤6 := by exact_mod_cast limited
    linarith only [lim,pi_gt_three]
  have bound := odd_tail dp (by positivity) limited small (terms d) (cutoff d).1 χ unit
  have eq := (theta.summable.sum_add_tsum_nat_add (terms d)).trans theta.tsum_eq
  have tailEq : (∑ j∈range (terms d),term d r χ j)-V= -(∑' j,term d r χ (j+terms d)) := by linarith
  rw [tailEq,abs_neg]
  exact bound.trans_lt (full_error dp' (by exact_mod_cast cap) limited)

/-- This counts the odd indices per conductor before testing character zeros. -/
theorem terms_bound {d : ℕ} (cap : d≤2^2051) : (terms d:ℝ)≤2^1031 := by
  have s : sqrt (d:ℝ)≤(2:ℝ)^1026 := (sqrt_le_left (by positivity)).mpr (by
    rw [←pow_mul]
    exact (show (d:ℝ)≤2^2051 by exact_mod_cast cap).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
  rw [show (1031:ℕ)=1026+5 by decide,pow_add]
  linarith only [(cutoff d).2,s,show 57≤(2:ℝ)^1026 by norm_num1]

/-- At the larger full-size conductor the schedule includes more than 2^1029
odd positions, even when the same Jacobi symbol is used by all orders. -/
theorem full_size_work {N : ℕ} (wide : 2^2047≤N) : (2:ℝ)^1029 < terms (8*N) := by
  have low : 2^2050≤8*N := by
    rw [show 2050=3+2047 by decide,pow_add]
    exact Nat.mul_le_mul_left _ wide
  have root : (2:ℝ)^1025≤sqrt ((8*N:ℕ):ℝ) := (le_sqrt (by positivity) (by positivity)).mpr (by
    rw [←pow_mul]; exact_mod_cast low)
  rw [show (1029:ℕ)=1025+4 by decide,pow_add]
  linarith only [(cutoff (8*N)).1,root,show 0<(2:ℝ)^1025 by positivity]

/-- Frequency-independent absolute term precision and an independent bound on
accumulation suffice to round each integer special value for all seven orders. -/
theorem rounded {d : ℕ} (pos : 0<d) (cap : d≤2^2051) {r : ℕ} (limited : r≤6)
    (χ : ℕ → ℝ) (unit : ∀ n, |χ n|≤1) (z : ℤ) (theta : HasSum (term d r χ) (z:ℝ))
    (g : ℕ → ℝ) (each : ∀ j<terms d, |g j-term d r χ j|≤1/2^1035)
    (obs : ℝ) (acc : |obs-∑ j∈range (terms d),g j|≤1/16) : ⌊obs+1/2⌋=z := by
  have count := terms_bound cap
  have numerical : |(∑ j∈range (terms d),g j)-(∑ j∈range (terms d),term d r χ j)|≤1/16 := by
    rw [←sum_sub_distrib]
    have b := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=range (terms d)) (fun j h => each j (mem_range.mp h)))
    simp only [sum_const,card_range,nsmul_eq_mul] at b
    apply b.trans ((mul_le_mul_of_nonneg_right count (by positivity)).trans _)
    rw [show (1035:ℕ)=1031+4 by decide,pow_add]
    rw [mul_one_div,div_mul_eq_div_div,div_self (by positivity : (2:ℝ)^1031 ≠ 0)]
    norm_num
  have tail := truncated pos cap limited χ unit theta
  obtain ⟨h1,h2⟩ := abs_le.mp numerical
  obtain ⟨h3,h4⟩ := abs_le.mp acc
  obtain ⟨h5,h6⟩ := abs_lt.mp tail
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

end
end PrimeFactors.SmoothedEvenMomentTail
