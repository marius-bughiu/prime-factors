import PrimeFactors.ReflectedQuadraticLValues
import Mathlib.Data.Real.Pi.Bounds

/-! # Integer rounding after reflection at minus eight

The lattice calculation takes integrality of the ordinary value as an
explicit input. The direct series estimate counts terms of one particular
certificate, without assuming cancellation of its character coefficients. -/

namespace PrimeFactors.ReflectedIntegerPrecision

open Finset Complex QuadraticLSeriesPrecision ReflectedQuadraticLValues
open private PrimeFactors.QuadraticLSeriesPrecision.bounded from PrimeFactors.QuadraticLSeriesPrecision
open private PrimeFactors.QuadraticLSeriesPrecision.telescope from PrimeFactors.QuadraticLSeriesPrecision
noncomputable section

private def constant : ℝ := 315 / (2*Real.pi^9)

/-- Real multiplier from the absolutely convergent value at nine to minus eight. -/
def multiplier (d : ℕ) : ℝ := constant * (d:ℝ)^((17:ℝ)/2)

/-- Exact half of the spacing between neighboring unrestricted integer labels. -/
def radius (d : ℕ) : ℝ := 1 / (2*multiplier d)

theorem multiplier_cast (d : ℕ) : (multiplier d : ℂ) = scale d := by
  unfold multiplier constant scale
  push_cast [Complex.ofReal_cpow (Nat.cast_nonneg d)]
  ring

private theorem positive {d : ℕ} (hd : 0<d) : 0<multiplier d := by
  unfold multiplier constant
  positivity

private theorem squared (d : ℕ) : multiplier d^2=constant^2*(d:ℝ)^17 := by
  unfold multiplier
  rw [mul_pow, ←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  rw [show (17:ℝ)/2*↑(2:ℕ)=(17:ℕ) by norm_num,Real.rpow_natCast]

private theorem coefficient_bounds :
    1/(2:ℝ)^16 < constant^2 ∧ constant^2 < 1/(2:ℝ)^15 := by
  unfold constant
  rw [div_pow]
  have lo : (2*(3.14:ℝ)^9)^2 < (2*Real.pi^9)^2 := by gcongr; exact Real.pi_gt_d2
  have hi : (2*Real.pi^9)^2 < (2*(3.15:ℝ)^9)^2 := by gcongr; exact Real.pi_lt_d2
  constructor <;> apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  · linarith only [hi,show (2*(3.15:ℝ)^9)^2 < 315^2*2^16 by norm_num]
  · linarith only [lo,show (315:ℝ)^2*2^15 < (2*(3.14:ℝ)^9)^2 by norm_num]

private theorem scale_bounds {d u v i j : ℕ} (hd : 0<d) (low : 2^u≤d) (high : d≤2^v)
    (exLo : i*2+16≤u*17) (exHi : v*17≤j*2+15) :
    (2:ℝ)^i < multiplier d ∧ multiplier d < (2:ℝ)^j := by
  have dlo : (2:ℝ)^(u*17) ≤ (d:ℝ)^17 := by
    rw [pow_mul]; gcongr; exact_mod_cast low
  have dhi : (d:ℝ)^17 ≤ (2:ℝ)^(v*17) := by
    rw [pow_mul]; gcongr; exact_mod_cast high
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (positive hd).le
    rw [squared,←pow_mul]
    calc (2:ℝ)^(i*2) ≤ (2:ℝ)^(u*17)/2^16 := (le_div_iff₀ (by positivity)).mpr (by
           rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) exLo)
         _ ≤ (d:ℝ)^17 / 2^16 := by gcongr
         _ < constant^2*(d:ℝ)^17 := by
           rw [div_eq_inv_mul,←one_div]; gcongr; exact coefficient_bounds.1
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity : 0≤(2:ℝ)^j)
    rw [squared,←pow_mul]
    calc constant^2*(d:ℝ)^17 < 1/(2:ℝ)^15*(d:ℝ)^17 := by
           gcongr; exact coefficient_bounds.2
         _ ≤ 1/(2:ℝ)^15*2^(v*17) := by gcongr
         _ ≤ (2:ℝ)^(j*2) := by
           rw [one_div,inv_mul_eq_div]
           apply (div_le_iff₀ (by positivity)).mpr
           rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) exHi

/-- Branch-specific multiplier bounds valid for every 2048-bit product. -/
theorem full_scale {N : ℕ} (low : 2^2047≤N) (high : N<2^2048) :
    ((2:ℝ)^17408 < multiplier (4*N) ∧ multiplier (4*N)<(2:ℝ)^17418) ∧
    ((2:ℝ)^17417 < multiplier (8*N) ∧ multiplier (8*N)<(2:ℝ)^17426) := by
  exact ⟨scale_bounds (u:=2049) (v:=2050) (by omega) (by omega) (by omega) (by decide) (by decide),
    scale_bounds (u:=2050) (v:=2051) (by omega) (by omega) (by omega) (by decide) (by decide)⟩

private theorem radius_bounds {d i j : ℕ} (lo : (2:ℝ)^i<multiplier d) (hi : multiplier d<(2:ℝ)^j) :
    1/(2:ℝ)^(j+1)<radius d ∧ radius d<1/(2:ℝ)^(i+1) := by
  unfold radius
  rw [pow_succ',pow_succ']
  constructor <;> apply one_div_lt_one_div_of_lt
  · have h := lt_trans (by positivity : 0<(2:ℝ)^i) lo
    positivity
  · gcongr
  · positivity
  · gcongr

/-- Thresholds are absolute-error radii, in the normalized units at nine. -/
theorem full_radius {N : ℕ} (low : 2^2047≤N) (high : N<2^2048) :
    (1/(2:ℝ)^17419 < radius (4*N) ∧ radius (4*N)<1/(2:ℝ)^17409) ∧
    (1/(2:ℝ)^17427 < radius (8*N) ∧ radius (8*N)<1/(2:ℝ)^17418) :=
  ⟨radius_bounds (full_scale low high).1.1 (full_scale low high).1.2,
    radius_bounds (full_scale low high).2.1 (full_scale low high).2.2⟩

private theorem nearest {y : ℝ} {z : ℤ} (h : |y-z|<1/2) : round y=z := by
  rw [round_eq]
  apply Int.floor_eq_iff.mpr
  obtain ⟨l,u⟩ := abs_lt.mp h
  constructor <;> linarith

/-- Independent errors in the coefficient evaluation and the public scaling
factor. The rounded expression uses the actual numerical multiplier S'. -/
theorem error_budget {S S' x y : ℝ} {z : ℤ} (sp : 0≤S) (eq : S*y=z)
    (budget : S * |x-y| + |S'-S| * |x| < 1/2) : round (S'*x)=z := by
  apply nearest
  rw [←eq,show S'*x-S*y=S*(x-y)+(S'-S)*x by ring]
  apply (abs_add_le ..).trans_lt
  simpa only [abs_mul,abs_of_nonneg sp] using budget

/-- Under the ordinary integrality premise, an approximate real value at nine
rounds to the actual integer at minus eight. Numerical error includes all
errors in the supplied observation; the multiplier here is exact. -/
theorem round_reflected {N : ℕ} [NeZero N] {b : Bool}
    (input : FundamentalInput N b) (one : N%4=1) {z : ℤ}
    (integral : (dirichlet N b).LFunction (-8)=(z:ℂ)) {x : ℝ}
    (error : |x-(LSeries (coeff N b) 9).re|<radius (conductor N b)) :
    round (multiplier (conductor N b)*x)=z := by
  let d := conductor N b
  have h := (reflect input one).symm
  rw [integral,←multiplier_cast] at h
  have h' : (LSeries (coeff N b) 9).re=(z:ℝ)/multiplier d := by
    rw [h]; exact_mod_cast (Complex.ofReal_re ((z:ℝ)/multiplier d))
  have hp := positive (Nat.pos_of_ne_zero (NeZero.ne d))
  have budget := mul_lt_mul_of_pos_left error hp
  change multiplier d*_ < multiplier d*(1/(2*multiplier d)) at budget
  rw [←abs_of_pos hp,←abs_mul,h',mul_sub] at budget
  have e : multiplier d * ((z:ℝ)/multiplier d) = z := by field_simp
  have t : |multiplier d*x-z|<1/2 := by
    simpa only [abs_of_pos hp,e,show multiplier d*(1/(2*multiplier d))=1/2 by field_simp; ring] using budget
  exact nearest t

/-- A midpoint attains exactly the stated error for adjacent integer labels.
This concerns the unrestricted lattice, without asserting its labels arise
as field L-values at a fixed input. -/
theorem midpoint {d : ℕ} (hd : 0<d) (z : ℤ) :
    let x := ((z:ℝ)+1/2)/multiplier d
    |x-(z:ℝ)/multiplier d|=radius d ∧
    |x-((z:ℝ)+1)/multiplier d|=radius d := by
  dsimp only
  have hp := positive hd
  have r : 0≤radius d := by unfold radius; positivity
  constructor
  · rw [show ((z:ℝ)+1/2)/multiplier d-z/multiplier d=radius d by unfold radius; ring]
    exact abs_of_nonneg r
  · rw [show ((z:ℝ)+1/2)/multiplier d-(z+1)/multiplier d= -radius d by unfold radius; ring,
      abs_neg,abs_of_nonneg r]

/-- The literal series sum through B admits this absolute tail bound, for
any coefficient sequence bounded by one. This counts all integer indices. -/
theorem direct_tail {f : ℕ → ℂ} (bound : ∀ n, ‖f n‖≤1) {B : ℕ} (bp : 0<B) :
    ‖LSeries f 9 - ∑ n∈range (B+1), LSeries.term f 9 n‖ ≤ 1/(8*(B:ℝ)^8) := by
  let F := LSeries.term f 9
  let P := ∑ n∈range (B+1), F n
  have step (n : ℕ) (np : 0<n) : ‖F n‖≤1/(n:ℝ)^9 := by
    dsimp only [F]
    rw [LSeries.norm_term_eq,if_neg np.ne',show (9:ℂ).re=(9:ℕ) by norm_num,Real.rpow_natCast]
    gcongr
    exact bound n
  have finite (j : ℕ) : ‖∑ n∈range (B+1+j), F n - P‖ ≤
      (1/(B:ℝ)^8-1/((B+j:ℕ):ℝ)^8)/8 := by
    induction j with
    | zero => simp [P]
    | succ j ih =>
      let n := B+1+j
      have np : 0<n := by dsimp [n]; omega
      have tel := PrimeFactors.QuadraticLSeriesPrecision.telescope (by positivity : 0<((B+j:ℕ):ℝ)) (by decide : 0<8)
      have cast : (n:ℝ)=((B+j:ℕ):ℝ)+1 := by dsimp [n]; push_cast; ring
      have h := step n np
      rw [cast] at h
      have inc : (8:ℝ)/(((B+j:ℕ):ℝ)+1)^9=8*(1/(((B+j:ℕ):ℝ)+1)^9) := by ring
      norm_num only [Nat.cast_ofNat,show 8+1=9 by decide] at tel
      rw [inc] at tel
      rw [show B+1+(j+1)=(B+1+j)+1 by omega,sum_range_succ,
        show (∑ i ∈ range (B+1+j), F i)+F (B+1+j)-P = ((∑ i ∈ range (B+1+j), F i)-P)+F n by
          dsimp [n]; ring]
      apply (norm_add_le _ _).trans
      rw [show B+(j+1)=(B+j)+1 by omega,Nat.cast_add,Nat.cast_one]
      linarith only [ih,h,tel]
  have conv := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => bound n)
    (by norm_num : 1<(9:ℂ).re)
  apply le_of_tendsto ((conv.hasSum.tendsto_sum_nat.sub_const P).norm)
  filter_upwards [Filter.eventually_ge_atTop (B+1)] with M hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  apply (finite j).trans
  rw [show 1/(8*(B:ℝ)^8)=(1/(B:ℝ)^8)/8 by ring]
  have h : 0≤1/((B+j:ℕ):ℝ)^8 := by positivity
  linarith

/-- End-to-end version with the finite ordinary series as the observation. -/
theorem round_direct {N : ℕ} [NeZero N] {b : Bool}
    (input : FundamentalInput N b) (one : N%4=1) {z : ℤ}
    (integral : (dirichlet N b).LFunction (-8)=(z:ℂ)) {B : ℕ} (bp : 0<B)
    (budget : 1/(8*(B:ℝ)^8)<radius (conductor N b)) :
    round (multiplier (conductor N b)*(∑ n∈range (B+1), LSeries.term (coeff N b) 9 n).re)=z := by
  apply round_reflected input one integral
  have h := direct_tail (PrimeFactors.QuadraticLSeriesPrecision.bounded N b) bp
  have r := Complex.abs_re_le_norm (LSeries (coeff N b) 9 - ∑ n∈range (B+1), LSeries.term (coeff N b) 9 n)
  rw [Complex.sub_re,abs_sub_comm] at r
  exact (r.trans h).trans_lt budget

private theorem fitting {d B : ℕ} (hd : 0<d) (bp : 0<B) :
    1/(8*(B:ℝ)^8)<radius d ↔ multiplier d<4*(B:ℝ)^8 := by
  unfold radius
  have pos := positive hd
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

private theorem cutoff {d i j u v : ℕ} (hd : 0<d)
    (lo : (2:ℝ)^i<multiplier d) (hi : multiplier d<(2:ℝ)^j)
    (exLo : 2 + u * 8 ≤ i) (exHi : j ≤ 2 + v * 8) :
    (∀ B : ℕ, 0<B → 1/(8*(B:ℝ)^8)<radius d → 2^u<B) ∧
      1/(8*(((2^v:ℕ):ℝ))^8)<radius d := by
  have powers (k : ℕ) : 4*((2:ℝ)^k)^8=(2:ℝ)^(2+k*8) := by rw [pow_add,pow_mul]; norm_num
  constructor
  · intro B bp small
    have h := (fitting hd bp).mp small
    by_contra! bad
    have cast : (B:ℝ) ≤ (2:ℝ)^u := by exact_mod_cast bad
    have cmp : 4*(B:ℝ)^8≤4*((2:ℝ)^u)^8 := by gcongr
    rw [powers] at cmp
    exact (not_lt_of_ge (cmp.trans (pow_le_pow_right₀ (by norm_num) exLo))) (lo.trans h)
  · apply (fitting hd (by positivity)).mpr
    push_cast
    rw [powers]
    exact hi.trans_le (pow_le_pow_right₀ (by norm_num) exHi)

/-- Necessary and sufficient *bounds on this certificate*: the lower cutoff is
insufficient everywhere; the upper cutoff suffices everywhere at this width. -/
theorem full_direct_cutoff {N : ℕ} (low : 2^2047≤N) (high : N<2^2048) :
    ((∀ B : ℕ, 0<B → 1/(8*(B:ℝ)^8)<radius (4*N) → 2^2175<B) ∧
      1/(8*(((2^2177:ℕ):ℝ))^8)<radius (4*N)) ∧
    ((∀ B : ℕ, 0<B → 1/(8*(B:ℝ)^8)<radius (8*N) → 2^2176<B) ∧
      1/(8*(((2^2178:ℕ):ℝ))^8)<radius (8*N)) :=
  ⟨cutoff (by omega) (full_scale low high).1.1 (full_scale low high).1.2 (by decide) (by decide),
    cutoff (by omega) (full_scale low high).2.1 (full_scale low high).2.2 (by decide) (by decide)⟩


private theorem numeric_bounds {d : ℕ} (hd : 0<d) {a b : ℝ} (bp : 0≤b)
    (lb : a^2*(2*(3.141593:ℝ)^9)^2 < 315^2*(d:ℝ)^17)
    (ub : 315^2*(d:ℝ)^17 < b^2*(2*(3.141592:ℝ)^9)^2) :
    a<multiplier d ∧ multiplier d<b := by
  have sq : multiplier d^2=315^2*(d:ℝ)^17/(2*Real.pi^9)^2 := by
    rw [squared]; unfold constant; ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (positive hd).le
    rw [sq]
    apply (lt_div_iff₀ (by positivity)).mpr
    apply lt_of_le_of_lt _ lb
    gcongr
    exact Real.pi_lt_d6.le
  · apply lt_of_pow_lt_pow_left₀ 2 bp
    rw [sq]
    apply (div_lt_iff₀ (by positivity)).mpr
    apply lt_of_lt_of_le ub
    gcongr
    exact Real.pi_gt_d6.le

/-- At the public example 33=3·11, the direct certificate first succeeds
after 79 terms at conductor 132 and after 164 at conductor 264. -/
theorem control_33 :
    (∀ B : ℕ, 0<B → (1/(8*(B:ℝ)^8)<radius 132 ↔ 79≤B)) ∧
    (∀ B : ℕ, 0<B → (1/(8*(B:ℝ)^8)<radius 264 ↔ 164≤B)) := by
  have cut {d k : ℕ} (dp : 0<d)
      (lo : 4*(k:ℝ)^8<multiplier d) (hi : multiplier d<4*((k:ℝ)+1)^8)
      (B : ℕ) (bp : 0<B) : 1/(8*(B:ℝ)^8)<radius d ↔ k+1≤B := by
    rw [fitting dp bp]
    constructor
    · intro h
      by_contra! bad
      have le : B≤k := by omega
      have cast : (B:ℝ)≤(k:ℝ) := by exact_mod_cast le
      have cmp : 4*(B:ℝ)^8≤4*(k:ℝ)^8 := by gcongr
      exact (not_lt_of_ge cmp) (lo.trans h)
    · intro h
      have cast : (k:ℝ)+1≤(B:ℝ) := by exact_mod_cast h
      apply hi.trans_le
      gcongr
  have a := numeric_bounds (d:=132) (a:=4*(78:ℝ)^8) (b:=4*((78:ℝ)+1)^8)
    (by decide) (by positivity) (by norm_num) (by norm_num)
  have b := numeric_bounds (d:=264) (a:=4*(163:ℝ)^8) (b:=4*((163:ℝ)+1)^8)
    (by decide) (by positivity) (by norm_num) (by norm_num)
  exact ⟨cut (k:=78) (by decide) a.1 a.2, cut (k:=163) (by decide) b.1 b.2⟩

end
end PrimeFactors.ReflectedIntegerPrecision
