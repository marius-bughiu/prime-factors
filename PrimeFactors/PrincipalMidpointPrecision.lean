import PrimeFactors.AnalyticAccess
import PrimeFactors.OppositeEulerBoundary
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Precision versus square tests for the principal Euler correction. The
midpoint of the prime pair is the quantity with comparable cosine and cosh
increments at every gap, including the nearly equal-factor endpoint. -/

namespace PrimeFactors.PrincipalMidpointPrecision

open Real Set

/-- Raw real principal reading at the public endpoint. -/
noncomputable def observable (N : ℕ) [NeZero N] : ℝ :=
  -boundaryProbe N (OppositeEulerBoundary.frequency N)

/-- The measured quantity really is the real part of the unrotated
principal quotient at the public frequency. -/
theorem observable_eq_quotient {N : ℕ} [NeZero N] (size : 1<N) :
    let t := OppositeEulerBoundary.frequency N
    observable N = (DirichletCharacter.LFunctionTrivChar N ((t:ℂ)*Complex.I) /
      riemannZeta ((t:ℂ)*Complex.I)).re := by
  dsimp only
  have lg : 0<log (N:ℝ) := log_pos (by exact_mod_cast size)
  have he : OppositeEulerBoundary.frequency N * log N / 2=π := by
    rw [show OppositeEulerBoundary.frequency N * log N=2*π by
      exact div_mul_cancel₀ _ lg.ne']
    ring
  rw [observable,boundaryProbe,he,Complex.exp_pi_mul_I,neg_one_mul,Complex.neg_re,neg_neg]

private theorem sinh_convex (D : ℝ) : ConvexOn ℝ (Icc 0 D) sinh := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := cosh) (f'' := sinh)
    (convex_Icc 0 D) continuous_sinh.continuousOn
  · intro x _; exact (hasDerivAt_sinh x).hasDerivWithinAt
  · intro x _; exact (hasDerivAt_cosh x).hasDerivWithinAt
  · intro x hx; exact Real.sinh_nonneg_iff.mpr (interior_subset hx).1

/-- Exact lower and upper derivative comparisons, with the endpoint value of
sin(tD)/sinh(D) as the lower constant. -/
theorem derivative_bounds {t D z : ℝ} (ht : 0<t) (hD : 0<D) (arc : t*D≤π)
    (hz : z ∈ Icc 0 D) :
    sin (t*D)/sinh D * sinh z ≤ sin (t*z) ∧ sin (t*z) ≤ t*sinh z := by
  let w := z/D
  have hw : w≤1 := (div_le_one hD).mpr hz.2
  have wp : 0≤w := div_nonneg hz.1 hD.le
  have weq : w*D=z := div_mul_cancel₀ _ hD.ne'
  have eq : w*(t*D)=t*z := by rw [← mul_left_comm, weq]
  have add : 1-w+w=1 := by ring
  have sline := (sinh_convex D).2 ⟨le_rfl,hD.le⟩ ⟨hD.le,le_rfl⟩ (sub_nonneg.mpr hw) wp add
  have cline := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,Real.pi_pos.le⟩
    ⟨mul_nonneg ht.le hD.le,arc⟩ (sub_nonneg.mpr hw) wp add
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero, weq] at sline
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, eq] at cline
  have pos := Real.sinh_pos_iff.mpr hD
  have sinpos := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.le hD.le) arc
  constructor
  · calc
      _ ≤ sin (t*D)/sinh D * (w*sinh D) := mul_le_mul_of_nonneg_left sline (div_nonneg sinpos pos.le)
      _ = w*sin (t*D) := by field_simp; ring
      _ ≤ _ := cline
  · exact (Real.sin_le (mul_nonneg ht.le hz.1)).trans
      (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hz.1) ht.le)

/-- Exact two-sided finite-difference inequality valid over the whole
balanced interval and every subinterval left over from a pretest. -/
theorem secant {t D x y : ℝ} (ht : 0<t) (hD : 0<D) (arc : t*D≤π)
    (hx : x ∈ Icc 0 D) (hy : y ∈ Icc 0 D) (order : x≤y) :
    (t*sin (t*D)/sinh D)*(cosh y-cosh x) ≤ cos (t*x)-cos (t*y) ∧
    cos (t*x)-cos (t*y) ≤ t^2*(cosh y-cosh x) := by
  let c := t*sin (t*D)/sinh D
  have dcos (z : ℝ) : HasDerivAt (fun v => cos (t*v)) (-sin (t*z)*t) z := by
    simpa using (Real.hasDerivAt_cos _).comp z ((hasDerivAt_id z).const_mul t)
  have lower : AntitoneOn (fun z => cos (t*z) + c*cosh z) (Icc 0 D) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => -sin (t*z)*t + c*sinh z)
      (convex_Icc _ _) (by fun_prop)
    · intro z _; exact ((dcos z).add ((Real.hasDerivAt_cosh z).const_mul c)).hasDerivWithinAt
    · intro z hz
      have hh := mul_le_mul_of_nonneg_left (derivative_bounds ht hD arc (interior_subset hz)).1 ht.le
      dsimp [c]
      simp only [div_eq_mul_inv] at *
      linarith only [hh]
  have upper : MonotoneOn (fun z => cos (t*z) + t^2*cosh z) (Icc 0 D) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => -sin (t*z)*t + t^2*sinh z)
      (convex_Icc _ _) (by fun_prop)
    · intro z _; exact ((dcos z).add ((Real.hasDerivAt_cosh z).const_mul (t^2))).hasDerivWithinAt
    · intro z hz
      nlinarith [mul_le_mul_of_nonneg_left (derivative_bounds ht hD arc (interior_subset hz)).2 ht.le]
  have lo := lower hx hy order
  have hi := upper hx hy order
  dsimp [c] at lo hi
  constructor <;> linarith

/-- On the full-width frequency range the lower and upper constants are
within two percent throughout the balanced interval. -/
theorem balanced_constant {t : ℝ} (ht : 0<t) (tiny : t≤1/128) :
    49/50*t^2 ≤ t*sin (t*(log 2/2))/sinh (log 2/2) := by
  let D := log 2/2
  have low : 34657/100000 < D := by dsimp [D]; linarith [Real.log_two_gt_d9]
  have cap : D < 35/100 := by dsimp [D]; linarith [Real.log_two_lt_d9]
  have pos : 0<D := by linarith
  have sp := Real.sinh_pos_iff.mpr pos
  have sh : sinh D < 3536/10000 := by
    have eq := Real.cosh_two_mul D
    rw [show 2*D=log 2 by dsimp [D]; ring, Real.cosh_log (by norm_num : (0:ℝ)<2), Real.cosh_sq] at eq
    nlinarith
  let z := t*D
  have zp : 0<z := mul_pos ht pos
  have zSmall : z<1/300 := by
    dsimp [z]
    nlinarith [mul_le_mul_of_nonneg_right tiny pos.le]
  have zsq : z^2≤1/90000 := by nlinarith [sq_nonneg (z-1/300),mul_nonneg (by linarith : 0≤1/300-z) (by linarith : 0≤1/300+z)]
  have sinz := Real.sin_gt_sub_cube zp (by linarith)
  have sl : (99999/100000)*z ≤ sin z := by
    nlinarith [mul_le_mul_of_nonneg_right zsq zp.le]
  change 49/50*t^2 ≤ t*sin z/sinh D
  apply (le_div_iff₀ sp).mpr
  have pre : 49/50*sinh D ≤ (99999/100000)*D := by linarith
  have hs : 49/50*t*sinh D ≤ sin z := by
    dsimp [z] at sl
    nlinarith [mul_le_mul_of_nonneg_left pre ht.le]
  nlinarith [mul_le_mul_of_nonneg_left hs ht.le]

/-- At the public endpoint the dephasing factor is minus one. -/
theorem true_reading {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    [NeZero (p*q)] : observable (p*q) = 2+2*cos (OppositeEulerBoundary.frequency (p*q)*
      ((log q-log p)/2)) := by
  let t := OppositeEulerBoundary.frequency (p*q)
  have prod : 1 < p*q := Nat.one_lt_mul_iff.mpr ⟨hp.pos,hq.pos,.inl hp.one_lt⟩
  have lg : 0 < log ((p*q:ℕ):ℝ) := log_pos (by exact_mod_cast prod)
  have ht : 0<t := div_pos (by positivity) lg
  have eq : t*log ((p*q:ℕ):ℝ)=2*π := div_mul_cancel₀ _ lg.ne'
  have h := PrimeFactors.ratioWave_semiprime hp hq ne ht
  rw [ratioWave,eq,show 2*π/2=π by ring,cos_pi] at h
  change -boundaryProbe (p*q) t = 2+2*cos (t*((log q-log p)/2))
  linarith

/-- Uniform two-sided sensitivity with an explicit constant at the
full-width frequencies. The left inequality also holds at zero gap. -/
theorem balanced_secant {t x y : ℝ} (ht : 0<t) (tiny : t≤1/128)
    (hx : x ∈ Icc 0 (log 2/2)) (hy : y ∈ Icc 0 (log 2/2)) :
    49/50*t^2*|cosh y-cosh x| ≤ |cos (t*x)-cos (t*y)| ∧
    |cos (t*x)-cos (t*y)| ≤ t^2*|cosh y-cosh x| := by
  wlog order : x≤y generalizing x y
  · rw [abs_sub_comm (cosh y),abs_sub_comm (cos (t*x))]
    exact this hy hx (le_of_not_ge order)
  have Dpos : 0 < log 2/2 := by linarith [Real.log_two_gt_d9]
  have arc : t*(log 2/2)≤π := by
    nlinarith [mul_le_mul_of_nonneg_right tiny Dpos.le, Real.log_two_lt_d9, Real.pi_gt_three]
  obtain ⟨hl,hh⟩ := secant ht Dpos arc hx hy order
  have ch : cosh x ≤ cosh y := Real.cosh_le_cosh.mpr
    (by simpa only [abs_of_nonneg hx.1,abs_of_nonneg hy.1] using order)
  have co : cos (t*y) ≤ cos (t*x) := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg ht.le hx.1) ((mul_le_mul_of_nonneg_left hy.2 ht.le).trans arc)
    (mul_le_mul_of_nonneg_left order ht.le)
  rw [abs_of_nonneg (sub_nonneg.mpr co),abs_of_nonneg (sub_nonneg.mpr ch)]
  exact ⟨(mul_le_mul_of_nonneg_right (balanced_constant ht tiny) (sub_nonneg.mpr ch)).trans hl,hh⟩

/-- Clip the approximate implied cosine before inverting it. This keeps
measurements slightly above four or below the balanced range well defined. -/
noncomputable def estimatedPhase (t reading : ℝ) : ℝ :=
  arccos (max (cos (t*(log 2/2))) (min 1 ((reading-2)/2)))/t

/-- Accuracy in the actual midpoint, allowing a coarse reading. -/
theorem center_error {t x radius reading : ℝ} (ht : 0<t) (tiny : t≤1/128)
    (hr : 0≤radius) (hx : x ∈ Icc 0 (log 2/2)) :
    49/25*t^2*|radius*cosh (estimatedPhase t reading)-radius*cosh x| ≤
      radius*|reading-(2+2*cos (t*x))| := by
  let D := log 2/2
  let c := (reading-2)/2
  let v := max (cos (t*D)) (min 1 c)
  let a := estimatedPhase t reading
  have Dpos : 0<D := by dsimp [D]; linarith [Real.log_two_gt_d9]
  have arc : t*D≤π := by dsimp [D] at *; nlinarith [mul_le_mul_of_nonneg_right tiny Dpos.le,
    Real.log_two_lt_d9, Real.pi_gt_three]
  have v₀ : cos (t*D)≤v := le_max_left _ _
  have v₁ : v≤1 := max_le (cos_le_one _) (min_le_left _ _)
  have ta : t*a=arccos v := by
    change t*(arccos v/t)=arccos v
    field_simp
  have av : cos (t*a)=v := ta ▸ Real.cos_arccos ((Real.neg_one_le_cos _).trans v₀) v₁
  have ha : a ∈ Icc 0 D := by
    refine ⟨div_nonneg (arccos_nonneg _) ht.le, (div_le_iff₀ ht).mpr ?_⟩
    have order := Real.arccos_le_arccos v₀
    rw [Real.arccos_cos (mul_nonneg ht.le Dpos.le) arc] at order
    simpa [mul_comm] using order
  have lo : cos (t*D) ≤ cos (t*x) := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg ht.le hx.1) arc (mul_le_mul_of_nonneg_left hx.2 ht.le)
  have clip : |v-cos (t*x)| ≤ |c-cos (t*x)| := by
    dsimp [v]
    rw [← max_sub_sub_right, ← min_sub_sub_right]
    exact abs_le.mpr ⟨le_max_of_le_right (le_min
      (by linarith [cos_le_one (t*x),abs_nonneg (c-cos (t*x))]) (neg_abs_le _)),
      max_le (by linarith [abs_nonneg (c-cos (t*x))]) ((min_le_right _ _).trans (le_abs_self _))⟩
  have sb := (balanced_secant ht tiny ha hx).1
  rw [abs_sub_comm (cosh x),av] at sb
  have he : |c-cos (t*x)| = |reading-(2+2*cos (t*x))|/2 := by
    rw [show c-cos (t*x) = (reading-(2+2*cos (t*x)))/2 by dsimp [c]; ring, abs_div]
    norm_num
  have h := sb.trans clip
  rw [he] at h
  change 49/25*t^2*|radius*cosh a-radius*cosh x|≤_
  rw [← mul_sub,abs_mul,abs_of_nonneg hr]
  nlinarith [mul_le_mul_of_nonneg_left h hr]

/-- At most B ordinary square tests are needed for a parity class. An index i
represents the Fermat midpoint 2i+residue. -/
noncomputable def indices (center : ℝ) (residue : ℕ) (B : ℕ) : Finset ℤ :=
  let last := ⌊(center+B-residue)/2⌋
  Finset.Ioc (last-B) last

theorem cost (center : ℝ) (residue B : ℕ) : (indices center residue B).card=B := by
  simp [indices,Int.card_Ioc]

theorem covers {center : ℝ} {a : ℤ} {residue B : ℕ}
    (close : |center-(2*(a:ℝ)+residue)| < B) : a ∈ indices center residue B := by
  obtain ⟨lo,hi⟩ := abs_lt.mp close
  simp only [indices, Finset.mem_Ioc]
  refine ⟨?_,Int.le_floor.mpr (by linarith)⟩
  have h : ⌊(center+(B:ℝ)-residue)/2⌋ < a+(B:ℤ) := Int.floor_lt.mpr
    (by push_cast; linarith)
  omega

/-- For odd factors the product alone gives the parity of the midpoint. -/
theorem midpoint_parity {p q : ℕ} (po : Odd p) (qo : Odd q) :
    ((p+q)/2)%2 = ((p*q+1)/2)%2 := by
  obtain ⟨a,rfl⟩ := po
  obtain ⟨b,rfl⟩ := qo
  rw [show (2*a+1)*(2*b+1)=4*(a*b)+(2*a+2*b+1) by ring]
  omega

open private PrimeFactors.factor_sum_cosh from PrimeFactors.AnalyticAccess

/-- Main coverage theorem. The center and candidate indices on the right use
only N, B, and the approximation to the observable. -/
theorem recover {p q B : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (podd : Odd p) (qodd : Odd q) (order : p<q) (balance : q≤2*p) (reading : ℝ)
    (ht : 0<OppositeEulerBoundary.frequency (p*q))
    (tiny : OppositeEulerBoundary.frequency (p*q)≤1/128)
    (error : |reading-observable (p*q)| <
      (49/25)*B*OppositeEulerBoundary.frequency (p*q)^2 / Real.sqrt (p*q:ℕ)) :
    (((p+q)/2/2:ℕ):ℤ) ∈ indices (Real.sqrt (p*q:ℕ) *
      cosh (estimatedPhase (OppositeEulerBoundary.frequency (p*q)) reading))
      (((p*q+1)/2)%2) B := by
  let t := OppositeEulerBoundary.frequency (p*q)
  let d := (log q-log p)/2
  let s := Real.sqrt (p*q:ℕ)
  let m := (p+q)/2
  have sp : 0<s := Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hp.pos hq.pos)
  have sum : 2*m=p+q := by
    obtain ⟨a,pa⟩ := podd; obtain ⟨b,qb⟩ := qodd
    dsimp [m]; omega
  have gm : s*cosh d=(m:ℝ) := by
    have he := PrimeFactors.factor_sum_cosh hp.pos hq.pos
    change 2*s*cosh d=(p:ℝ)+q at he
    have sm : 2*(m:ℝ)=(p:ℝ)+q := by exact_mod_cast sum
    linarith
  have rem : 2*(m/2) + ((p*q+1)/2)%2 = m := by
    rw [← midpoint_parity podd qodd]
    change 2*(m/2)+m%2=m
    omega
  have cr : 2*((m/2:ℕ):ℝ)+((((p*q+1)/2)%2:ℕ):ℝ)=(m:ℝ) := by exact_mod_cast rem
  apply covers
  change |s*cosh (estimatedPhase t reading) - (2*((((m/2:ℕ):ℤ):ℝ))+_)|<_
  simp only [Int.cast_natCast]
  rw [cr]
  have hc := center_error (reading:=reading) ht tiny sp.le
    (OppositeEulerBoundary.balanced_phase hp.pos order.le balance)
  change 49/25*t^2*|s*cosh (estimatedPhase t reading)-s*cosh d| ≤ s*|reading-(2+2*cos (t*d))| at hc
  change |reading-observable (p*q)| < (49/25)*B*t^2/s at error
  rw [true_reading hp hq order.ne] at error
  have he := (lt_div_iff₀ sp).mp error
  rw [gm] at hc
  change |reading-(2+2*cos (t*d))| * s < _ at he
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0≤49/25*t^2)]

/-- Uniform allowance for each candidate check at 2048 bits. -/
theorem full_rate {N : ℕ} (size : 2^2047≤N) (cap : N<2^2048) :
    0 < OppositeEulerBoundary.frequency N ∧ OppositeEulerBoundary.frequency N≤1/128 ∧
    1/(2:ℝ)^1039 < 49/25*OppositeEulerBoundary.frequency N^2/Real.sqrt N := by
  let t := OppositeEulerBoundary.frequency N
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have pl := Real.log_pos hn
  have lo : log ((2:ℝ)^2047) ≤ log N := Real.log_le_log (by positivity) (by exact_mod_cast size)
  have hi : log N < log ((2:ℝ)^2048) := Real.log_lt_log (by linarith) (by exact_mod_cast cap)
  rw [Real.log_pow] at lo hi
  norm_num only [Nat.cast_ofNat] at lo hi
  have ht : 1/240<t := (lt_div_iff₀ pl).mpr (by linarith [Real.pi_gt_three,Real.log_two_lt_d9])
  refine ⟨by linarith,(div_le_iff₀ pl).mpr (by linarith [Real.pi_lt_four,Real.log_two_gt_d9]),?_⟩
  have rs : Real.sqrt N < (2:ℝ)^1024 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    convert (show (N:ℝ)<2^2048 by exact_mod_cast cap) using 1
    ring
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
  change _ < 49/25*t^2
  calc
    _ < 1/(2:ℝ)^1039*2^1024 := mul_lt_mul_of_pos_left rs (by positivity)
    _ = 1/(2:ℝ)^15 := by norm_num
    _ < _ := by nlinarith only [mul_pos (sub_pos.mpr ht) (by linarith only [ht] : 0<t+1/240)]

/-- One measured real number and exactly B public indices. At B=1 this
gives one certified midpoint with no preliminary Fermat search. -/
theorem full_recover {p q B : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (podd : Odd p) (qodd : Odd q) (order : p<q) (balance : q≤2*p)
    (size : 2^2047≤p*q) (cap : p*q<2^2048) (reading : ℝ)
    (error : |reading-observable (p*q)| < (B:ℝ)/(2:ℝ)^1039) :
    (((p+q)/2/2:ℕ):ℤ) ∈ indices (Real.sqrt (p*q:ℕ) *
      cosh (estimatedPhase (OppositeEulerBoundary.frequency (p*q)) reading))
      (((p*q+1)/2)%2) B := by
  obtain ⟨ht,tiny,rate⟩ := full_rate size cap
  apply recover hp hq podd qodd order balance reading ht tiny
  refine error.trans_le ?_
  convert mul_le_mul_of_nonneg_left rate.le (Nat.cast_nonneg B) using 1 <;> ring

/-- When B+1 consecutive parity-compatible midpoint labels fit inside the
balanced real model, one transcript can represent all of them at the given
error. The interval may lie anywhere, including after any fixed Fermat
pretest. No prime-factor or integral-discriminant claim is made for a
hypothetical midpoint. -/
theorem grid_ambiguity {t radius base : ℝ} {B : ℕ} (ht : 0<t) (tiny : t≤1/128)
    (sp : 0<radius) (start : radius≤base) (finish : base+2*B≤radius*cosh (log 2/2)) :
    ∃ transcript : ℝ, ∀ i : ℕ, i≤B → ∃ z ∈ Icc 0 (log 2/2),
      radius*cosh z=base+2*i ∧ |2+2*cos (t*z)-transcript|≤2*B*t^2/radius := by
  let D := log 2/2
  have dp : 0<D := by dsimp [D]; linarith [Real.log_two_gt_d9]
  have cf : ContinuousOn (fun z : ℝ => radius*cosh z) (Icc 0 D) := by fun_prop
  have realize (i : ℕ) (hi : i≤B) : ∃ z ∈ Icc 0 D, radius*cosh z=base+2*i := by
    apply intermediate_value_Icc dp.le cf
    change radius*cosh 0 ≤ _ ∧ _ ≤ radius*cosh D
    rw [Real.cosh_zero,mul_one]
    constructor
    · linarith [Nat.cast_nonneg (α:=ℝ) i]
    · change _ ≤ radius*cosh (log 2/2)
      linarith [show (i:ℝ)≤B by exact_mod_cast hi]
  obtain ⟨x,hx,hzero⟩ := realize 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,mul_zero,add_zero] at hzero
  refine ⟨2+2*cos (t*x)-2*B*t^2/radius,?_⟩
  intro i hi
  obtain ⟨z,hz,hvalue⟩ := realize i hi
  refine ⟨z,hz,hvalue,?_⟩
  have ch : cosh x ≤ cosh z := le_of_mul_le_mul_left
    (show radius*cosh x ≤ radius*cosh z by rw [hvalue,hzero]; linarith [Nat.cast_nonneg (α:=ℝ) i]) sp
  have xz := Real.cosh_le_cosh.mp ch
  rw [abs_of_nonneg hx.1,abs_of_nonneg hz.1] at xz
  have arc : t*D≤π := by dsimp [D] at *; nlinarith [mul_le_mul_of_nonneg_right tiny dp.le,
    Real.log_two_lt_d9, Real.pi_gt_three]
  have co : cos (t*z) ≤ cos (t*x) := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg ht.le hx.1) ((mul_le_mul_of_nonneg_left hz.2 ht.le).trans arc)
    (mul_le_mul_of_nonneg_left xz ht.le)
  have bound := (balanced_secant ht tiny hx hz).2
  rw [abs_of_nonneg (sub_nonneg.mpr ch),abs_of_nonneg (sub_nonneg.mpr co)] at bound
  have d : radius*(cosh z-cosh x)=2*i := by rw [mul_sub,hvalue,hzero]; ring
  have b : radius*(cos (t*x)-cos (t*z)) ≤ t^2*(2*B) := calc
    _ ≤ radius*(t^2*(cosh z-cosh x)) := mul_le_mul_of_nonneg_left bound sp.le
    _ = t^2*(2*i) := by rw [←d]; ring
    _ ≤ _ := by gcongr
  apply abs_le.mpr
  constructor
  · have e : cos (t*x)-cos (t*z) ≤ 2*B*t^2/radius := (le_div_iff₀ sp).mpr (by nlinarith)
    linarith
  · linarith

/-- Arithmetic certificate for the finite Hurwitz-sum control. -/
theorem control : Nat.Prime 199 ∧ Nat.Prime 383 ∧ 199*383=76217 ∧
    276^2<76217 ∧ 76217<277^2 ∧ 291^2-76217=92^2 ∧ 291-277+1=15 ∧
    (291-277)/2+1=8 := by norm_num

end PrimeFactors.PrincipalMidpointPrecision
