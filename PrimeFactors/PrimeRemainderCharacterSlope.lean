import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Totient
import PrimeFactors.Certificate
import PrimeFactors.MaskedPrimeErrorSlope
import PrimeFactors.WideResiduePrimeSupply

/-! Arithmetic information in the modulus-`N` progression sum and its centered
remainder. The finite sum is public. The inequalities for noisy remainders
are deterministic statements about measurements, without assuming any
analytic procedure that supplies those measurements. -/
namespace PrimeFactors.PrimeRemainderCharacterSlope

open Finset

/-- On one progression, twisting arbitrary complex weights by any character
of the progression modulus simply rescales the result by a single value. -/
theorem twist_class (N a : ℕ) (χ : DirichletCharacter ℂ N) (S : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ S.filter (fun n => n ≡ a [MOD N]), χ n * f n) =
      χ a * ∑ n ∈ S.filter (fun n => n ≡ a [MOD N]), f n := by
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [(ZMod.natCast_eq_natCast_iff n a N).mpr (mem_filter.mp hn).2]

theorem twist_one (N : ℕ) (χ : DirichletCharacter ℂ N) (S : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ S.filter (fun n => n ≡ 1 [MOD N]), χ n * f n) =
      ∑ n ∈ S.filter (fun n => n ≡ 1 [MOD N]), f n := by
  simpa using twist_class N 1 χ S f

/-- The released reciprocal-weight sum at integer endpoints in residue class one. -/
noncomputable def raw (d : ℕ) [Fact d.Prime] (N t : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 t).filter (fun n => n ≡ 1 [MOD N]), MaskedPrimeErrorSlope.term d t n

theorem raw_below {d N t : ℕ} [Fact d.Prime] (large : 1 < N) (short : t < N) :
    raw d N t = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨inRange, residue⟩ := mem_filter.mp hn
  have hn := (mem_Icc.mp inRange).2.trans_lt short
  obtain rfl := residue.eq_of_lt_of_lt hn large
  simp [MaskedPrimeErrorSlope.term]

/-- At fixed input, the additive centering constant is independent of the endpoint. -/
noncomputable def remainder (d : ℕ) [Fact d.Prime] (N : ℕ) (C : ℝ) (t : ℕ) : ℝ :=
  raw d N t - Real.log t / N.totient - C

/-- All centered linear comparisons carry at most the single reciprocal-totient coefficient. -/
theorem weighted {ι : Type*} (d : ℕ) [Fact d.Prime] (N : ℕ) (C : ℝ)
    (S : Finset ι) (c : ι → ℝ) (t : ι → ℕ) (cancel : ∑ i ∈ S, c i = 0) :
    (∑ i ∈ S, c i * remainder d N C (t i)) =
      (∑ i ∈ S, c i * raw d N (t i)) - (∑ i ∈ S, c i * Real.log (t i)) / N.totient := by
  simp only [remainder, mul_sub, ← mul_div_assoc, sum_sub_distrib,
    ← sum_div, ← sum_mul, cancel, zero_mul, sub_zero]

/-- For log-equally-spaced endpoints the second difference is completely enumerable. -/
theorem second_difference (d : ℕ) [Fact d.Prime] (N x k : ℕ) (C : ℝ) (hx : 0 < x)
    (hk : 0 < k) :
    remainder d N C (k*(k*x)) - 2*remainder d N C (k*x) + remainder d N C x =
    raw d N (k*(k*x)) - 2*raw d N (k*x) + raw d N x := by
  have xnz : (x:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have knz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [remainder, Nat.cast_mul, Real.log_mul knz (mul_ne_zero knz xnz),
    Real.log_mul knz xnz]
  ring

/-- At separated endpoints a supplied centered difference gives the totient exactly. -/
theorem recover (d : ℕ) [Fact d.Prime] {N x y : ℕ} (C : ℝ)
    (pos : 0 < N) (hx : 0 < x) (hxy : x < y) :
    (Real.log y - Real.log x) /
      (raw d N y - raw d N x - (remainder d N C y - remainder d N C x)) = N.totient := by
  have ph : (N.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr pos).ne'
  have xy : Real.log (x:ℝ) < Real.log (y:ℝ) :=
    Real.log_lt_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have reduce : raw d N y - raw d N x - (remainder d N C y - remainder d N C x) =
      (Real.log y - Real.log x) / N.totient := by unfold remainder; ring
  rw [reduce, div_div_eq_mul_div]
  field_simp [sub_ne_zero.mpr xy.ne']

private theorem intervals {u v e : ℝ} :
    (∃ z, |z-u| ≤ e ∧ |z-v| ≤ e) ↔ |u-v| ≤ 2*e := by
  constructor
  · rintro ⟨z,l,r⟩
    rw [abs_le] at l r ⊢
    constructor <;> linarith
  · intro h
    rw [abs_le] at h
    exact ⟨(u+v)/2, abs_le.mpr (by constructor <;> linarith),
      abs_le.mpr (by constructor <;> linarith)⟩

/-- Exact error threshold for observing two slopes on an entire interval when each
has an unknown constant. A shared report at each point is possible precisely up to
this threshold. The two endpoints alone attain the same threshold. -/
theorem indistinguishable {L H a b e : ℝ} (lh : L ≤ H) :
    (∃ C : ℝ, ∀ x ∈ Set.Icc L H, ∃ z : ℝ, |z-x*a| ≤ e ∧ |z-(x*b+C)| ≤ e) ↔
      (H-L)*|a-b| ≤ 4*e := by
  constructor
  · rintro ⟨C,h⟩
    have low := intervals.mp (h L ⟨le_rfl,lh⟩)
    have high := intervals.mp (h H ⟨lh,le_rfl⟩)
    rw [abs_le] at low high
    rw [← abs_of_nonneg (sub_nonneg.mpr lh), ← abs_mul, abs_le]
    constructor <;> linarith
  · intro bound
    refine ⟨((L+H)/2)*(a-b), fun x hx => intervals.mpr ?_⟩
    rw [show x*a-(x*b+(L+H)/2*(a-b)) = (x-(L+H)/2)*(a-b) by ring, abs_mul]
    have dist : |x-(L+H)/2| ≤ (H-L)/2 := abs_le.mpr (by
      obtain ⟨lo,hi⟩ := hx
      constructor <;> linarith)
    linarith [mul_le_mul_of_nonneg_right dist (abs_nonneg (a-b))]

/-- With candidate totients u,v the difference of the two slopes is explicit. -/
theorem reciprocal_gap {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    |1/u - 1/v| = (v-u)/(u*v) := by
  have pos := hu.trans_le hv
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hu hv))]
  field_simp

/-- The published EHP Corollary 2 radius already exceeds the square root
throughout its domain, irrespective of the coefficient involving the totient. -/
theorem count_radius_floor {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx : (N:ℝ) ≤ x) :
    Real.sqrt x ≤ WideResiduePrimeSupply.ehpError N x := by
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have x1 := n1.trans hx
  have sx : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt x1
  have ln := Real.log_nonneg n1
  have lx := Real.log_nonneg x1
  unfold WideResiduePrimeSupply.ehpError
  have first : 0 ≤ (1/(8*Real.pi*(N.totient:ℝ))+1/(6*Real.pi))*Real.sqrt x*Real.log x :=
    by positivity
  nlinarith only [first, sx, mul_nonneg ln (Real.sqrt_nonneg x)]

/-- On a dyadic band beginning at X≥4, li(2X)−li(X) ≤ X. -/
theorem increment_upper {X : ℕ} (hx : 4 ≤ X) :
    WideResiduePrimeSupply.increment X X ≤ X := by
  have x4 : (4:ℝ) ≤ X := by exact_mod_cast hx
  have ord : (X:ℝ) ≤ ((X+X:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right X X
  have log4 : 1 ≤ Real.log (4:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  have logpos (t : ℝ) (ht : (X:ℝ) ≤ t) : 1 ≤ Real.log t :=
    log4.trans (Real.log_le_log (by norm_num) (x4.trans ht))
  have cont : ContinuousOn (fun t : ℝ => 1/Real.log t) (Set.Icc (X:ℝ) ((X+X:ℕ):ℝ)) := by
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono (fun t ht => (by linarith only [x4,ht.1] : 0<t).ne')
    · intro t ht; exact (by linarith only [logpos t ht.1] : 0<Real.log t).ne'
  have bound := intervalIntegral.integral_mono_on (f:=fun t : ℝ => 1/Real.log t)
    (g:=fun _ : ℝ => 1) (μ:=MeasureTheory.volume) ord (cont.intervalIntegrable_of_Icc ord)
    intervalIntegrable_const (by
      intro t ht
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (logpos t ht.1))
  simpa only [WideResiduePrimeSupply.increment, intervalIntegral.integral_const, Nat.cast_add,
    smul_eq_mul, add_sub_cancel_left, mul_one] using bound

/-- On the prime-count scale with log-integral increment I≤h², two candidate
totients have overlapping square-root error bars whenever h(v−u)≤2uv. -/
theorem count_overlap {u v I h : ℝ} (hu : 0 < u) (hv : u ≤ v) (hi : 0 ≤ I)
    (hh : 0 ≤ h) (cap : I ≤ h^2) (small : h*(v-u) ≤ 2*(u*v)) :
    ∃ z : ℝ, |z-I/u| ≤ h ∧ |z-I/v| ≤ h := by
  apply intervals.mpr
  rw [show I/u-I/v=I*(1/u-1/v) by ring, abs_mul, abs_of_nonneg hi, reciprocal_gap hu hv,
    ← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos hu (hu.trans_le hv))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left small hh]

/-- Applied to the two-endpoint EHP bound, both candidate main terms admit a
common real-valued count. The published radius is even larger than the one used. -/
theorem dyadic_overlap {N X : ℕ} (hN : 3 ≤ N) (hx : 4 ≤ X) (domain : N ≤ X)
    {u v : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (small : Real.sqrt X*(v-u) ≤ 2*(u*v)) :
    ∃ z : ℝ, |z-WideResiduePrimeSupply.increment X X/u| ≤ WideResiduePrimeSupply.ehpError N X ∧
      |z-WideResiduePrimeSupply.increment X X/v| ≤ WideResiduePrimeSupply.ehpError N X := by
  have rad := count_radius_floor hN (by exact_mod_cast domain : (N:ℝ) ≤ X)
  have ord : (X:ℝ) ≤ ((X+X:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right X X
  have inc : 0 ≤ WideResiduePrimeSupply.increment X X := by
    apply intervalIntegral.integral_nonneg ord
    intro x h
    exact one_div_nonneg.mpr (Real.log_nonneg ((by exact_mod_cast (show 1 ≤ X by omega) :
      (1:ℝ) ≤ X).trans h.1))
  have cap := increment_upper hx
  obtain ⟨z,l,r⟩ := count_overlap hu hv inc (Real.sqrt_nonneg X)
    (by simpa only [Real.sq_sqrt (Nat.cast_nonneg X)] using cap) small
  exact ⟨z,l.trans rad,r.trans rad⟩

/-- Exact factors, totient, first contributing prime's progression index,
and the necessary prime-count horizon for the two bounded test labels. -/
theorem control : ExactFactorization 28907 [137,211] ∧ (28907:ℕ).totient = 28560 ∧
    Nat.Prime 1445351 ∧ 1445351 = 1+50*(28907:ℕ) ∧
    (2*28552*28560/(28560-28552):ℕ)^2 = 41559421483238400 := by
  refine ⟨?_,?_,by norm_num,by decide,by decide⟩
  · norm_num [ExactFactorization]
  · rw [show (28907:ℕ)=137*211 by decide,Nat.totient_mul (by decide : Nat.Coprime 137 211),
      Nat.totient_prime (by norm_num : Nat.Prime 137),
      Nat.totient_prime (by norm_num : Nat.Prime 211)]

end PrimeFactors.PrimeRemainderCharacterSlope
