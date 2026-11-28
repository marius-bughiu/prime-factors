import PrimeFactors.QuotientStripNeighborCertificate

/-!
# Bounding the product on a rectangle of two weighted sums

The inverse-coordinate product is a homogeneous quadratic in the two sums.
Its minimum is at a corner. For a positive product, following the ray from
the origin gives a point on a far edge with at least as large a product.
Each edge bound is a clipped quadratic using its own sum coordinate.
-/

namespace PrimeFactors.QuotientStripRectangleExtrema

noncomputable def product (a b u v z w : ℝ) := (v*z-b*w)*(a*w-u*z)

private theorem first_edge_min {a b u v l h z w : ℝ} (cap : 0≤u*v)
    (low : l≤z) (high : z≤h) :
    min (product a b u v l w) (product a b u v h w)≤product a b u v z w := by
  by_cases inc : u*v*(z+l)≤(a*v+b*u)*w
  · apply (min_le_left ..).trans
    unfold product
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr inc)]
  · apply (min_le_right ..).trans
    unfold product
    have bound := (le_of_not_ge inc).trans (mul_le_mul_of_nonneg_left (show z+l≤z+h by linarith) cap)
    nlinarith only [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr bound)]

private theorem swapped (a b u v z w : ℝ) : product u v a b w z=product a b u v z w := by
  unfold product; ring

/-- Four corner tests suffice for the lower bound everywhere in the box. -/
theorem corners {a b u v zl zh wl wh z w B : ℝ} (k : 0≤a*b) (h : 0≤u*v)
    (zlo : zl≤z) (zhi : z≤zh) (wlo : wl≤w) (whi : w≤wh)
    (ll : B<product a b u v zl wl) (lh : B<product a b u v zl wh)
    (hl : B<product a b u v zh wl) (hh : B<product a b u v zh wh) :
    B<product a b u v z w := by
  have bound (j : ℝ) (lo : B<product a b u v j wl) (hi : B<product a b u v j wh) :
      B<product a b u v j w := by
    have r := first_edge_min (a:=u) (b:=v) (w:=j) k wlo whi
    exact (lt_min lo hi).trans_le (by simpa only [swapped a b u v] using r)
  exact (lt_min (bound _ ll lh) (bound _ hl hh)).trans_le (first_edge_min h zlo zhi)

/-- Positive sums increase along their common ray until one upper endpoint.
The other coordinate stays inside the original rectangle. -/
theorem outer_edges {a b u v zl zh wl wh z w B : ℝ} (bp : 0<B) (zp : 0<z) (wp : 0<w)
    (zlo : zl≤z) (zhi : z≤zh) (wlo : wl≤w) (whi : w≤wh)
    (first : ∀ y, wl≤y → y≤wh → product a b u v zh y<B)
    (second : ∀ x, zl≤x → x≤zh → product a b u v x wh<B) :
    product a b u v z w<B := by
  by_cases neg : product a b u v z w≤0
  · exact neg.trans_lt bp
  let t := min (zh/z) (wh/w)
  have one : 1≤t := le_min ((le_div_iff₀ zp).mpr (by simpa using zhi))
    ((le_div_iff₀ wp).mpr (by simpa using whi))
  have zlow : zl≤t*z := zlo.trans (le_mul_of_one_le_left zp.le one)
  have wlow : wl≤t*w := wlo.trans (le_mul_of_one_le_left wp.le one)
  have zhigh : t*z≤zh := (le_div_iff₀ zp).mp (min_le_left ..)
  have whigh : t*w≤wh := (le_div_iff₀ wp).mp (min_le_right ..)
  have edge : product a b u v (t*z) (t*w)<B := by
    rcases le_total (zh/z) (wh/w) with l|r
    · have eqn : t*z=zh := by dsimp [t]; rw [min_eq_left l,div_mul_cancel₀ _ zp.ne']
      rw [eqn]; exact first _ wlow whigh
    · have eqn : t*w=wh := by dsimp [t]; rw [min_eq_right r,div_mul_cancel₀ _ wp.ne']
      rw [eqn]; exact second _ zlow zhigh
  have id : product a b u v (t*z) (t*w)=t^2*product a b u v z w := by unfold product; ring
  rw [id] at edge
  have ge : 1≤t^2 := by nlinarith only [one,sq_nonneg (t-1)]
  exact (le_mul_of_one_le_left (le_of_not_ge neg) ge).trans_lt edge

noncomputable def gap (a b u v z w : ℝ) := 2*(a*b)*w-(a*v+b*u)*z

noncomputable def edgeGap (a b u v z wl wh : ℝ) :=
  max 0 (max (gap a b u v z wl) (-(gap a b u v z wh)))

private theorem edge_upper {a b u v z wl wh w : ℝ} (k : 0<a*b) (det : (a*v-b*u)^2=1)
    (lo : wl≤w) (hi : w≤wh) :
    4*(a*b)*product a b u v z w ≤ z^2-(edgeGap a b u v z wl wh)^2 := by
  have low : gap a b u v z wl≤gap a b u v z w :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left lo (by linarith : 0≤2*(a*b))) _
  have high : gap a b u v z w≤gap a b u v z wh :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left hi (by linarith : 0≤2*(a*b))) _
  have limit : edgeGap a b u v z wl wh≤|gap a b u v z w| :=
    max_le (abs_nonneg _) (max_le (low.trans (le_abs_self _)) ((neg_le_neg high).trans (neg_le_abs _)))
  have sq := pow_le_pow_left₀ (le_max_left 0 _) limit 2
  rw [sq_abs] at sq
  have id : 4*(a*b)*product a b u v z w=z^2-(gap a b u v z w)^2 := by
    unfold product gap
    linear_combination z^2*det
  rw [id]
  exact sub_le_sub_left sq _

/-- Division-free tests for the upper bound on both outer edges. A zero
coefficient in the second form makes that edge affine and its corners suffice. -/
theorem clipped_edges {a b u v zl zh wl wh z w B : ℝ}
    (k : 0<a*b) (h : 0≤u*v) (det : (a*v-b*u)^2=1) (bp : 0<B) (zp : 0<z) (wp : 0<w)
    (zlo : zl≤z) (zhi : z≤zh) (wlo : wl≤w) (whi : w≤wh)
    (zbound : zh^2-(edgeGap a b u v zh wl wh)^2<4*(a*b)*B)
    (wbound : if 0<u*v then wh^2-(edgeGap u v a b wh zl zh)^2<4*(u*v)*B else
      product a b u v zl wh<B ∧ product a b u v zh wh<B) :
    product a b u v z w<B := by
  apply outer_edges bp zp wp zlo zhi wlo whi
  · intro y lo hi
    exact lt_of_mul_lt_mul_left (a:=4*(a*b)) ((edge_upper k det lo hi).trans_lt zbound) (by linarith)
  · intro x lo hi
    by_cases pos : 0<u*v
    · rw [if_pos pos] at wbound
      have det' : (u*b-v*a)^2=1 := by nlinarith only [det]
      have eq := (edge_upper pos det' lo hi).trans_lt wbound
      rw [swapped] at eq
      exact lt_of_mul_lt_mul_left eq (by positivity)
    · rw [if_neg pos] at wbound
      have zero : u*v=0 := le_antisymm (le_of_not_gt pos) h
      by_cases slope : 0≤(a*v+b*u)*wh
      · apply lt_of_le_of_lt _ wbound.2
        unfold product
        nlinarith only [mul_nonneg (sub_nonneg.mpr hi) slope,
          congrArg (·*x^2) zero,congrArg (·*zh^2) zero]
      · apply lt_of_le_of_lt _ wbound.1
        unfold product
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) (le_of_not_ge slope),
          congrArg (·*x^2) zero,congrArg (·*zl^2) zero]

open QuotientStripNeighborCertificate

/-- Convert real bounds for the quadratic into an exact integer product
using an independently supplied modular match. -/
theorem exact_of_real_bounds {a b u v N M z w : ℤ} (unit : (a*v-b*u)^2=1) (mp : 0<M)
    (same : coordX a b u v z w*coordY a b u v z w ≡ N [ZMOD M])
    (low : (N:ℝ)-M<product a b u v z w) (high : product a b u v z w<(N:ℝ)+M) :
    coordX a b u v z w*coordY a b u v z w=N := by
  have eqn : coordX a b u v z w*coordY a b u v z w=(v*z-b*w)*(a*w-u*z) := by
    unfold coordX coordY
    linear_combination ((v*z-b*w)*(a*w-u*z))*unit
  apply exact_of_modEq mp same
  · rw [eqn]
    unfold product at low
    exact_mod_cast low
  · rw [eqn]
    unfold product at high
    exact_mod_cast high

/-- The corner-and-edge test certifies this entire rectangle at modulus
65537. The bound using independent extrema of the sum and gap fails. -/
theorem sharp_control {z w : ℤ} (zl : 144998≤z) (zh : z≤145048)
    (wl : 22393≤w) (wh : w≤22408)
    (modular : coordX 7 6 1 1 z w*coordY 7 6 1 1 z w ≡ 125102401 [ZMOD 65537]) :
    coordX 7 6 1 1 z w*coordY 7 6 1 1 z w=125102401 := by
  apply exact_of_real_bounds (by decide) (by decide) modular
  · apply corners (zl:=144998) (zh:=145048) (wl:=22393) (wh:=22408)
      (by norm_num) (by norm_num) (by exact_mod_cast zl) (by exact_mod_cast zh)
      (by exact_mod_cast wl) (by exact_mod_cast wh) <;> norm_num [product]
  · apply clipped_edges (zl:=144998) (zh:=145048) (wl:=22393) (wh:=22408)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast (by omega : (0:ℤ)<z)) (by exact_mod_cast (by omega : (0:ℤ)<w))
      (by exact_mod_cast zl) (by exact_mod_cast zh) (by exact_mod_cast wl) (by exact_mod_cast wh)
      <;> norm_num [edgeGap,gap,max_def]

theorem sharp_witness :
    coordX 7 6 1 1 145013 22402=10601 ∧ coordY 7 6 1 1 145013 22402=11801 ∧
    coordX 7 6 1 1 145013 22402*coordY 7 6 1 1 145013 22402=125102401 ∧
    (145048:ℤ)^2-(lowerAbs (projectedGap 7 6 1 1 145048 22393)
      (projectedGap 7 6 1 1 144998 22408))^2≥4*(7*6)*(125102401+65537) := by
  exact ⟨by decide,by decide,sharp_control (by decide) (by decide) (by decide) (by decide)
    (by decide),by decide⟩

end PrimeFactors.QuotientStripRectangleExtrema
