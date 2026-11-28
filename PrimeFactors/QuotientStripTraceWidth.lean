import PrimeFactors.QuotientStripTraceContent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Width of weighted traces on public factor-ratio bins

The public interval for the smaller factor is rounded inward to integers.
The trace interval is the integer ceiling of its real minimum through the
integer floor of its real maximum on that rounded factor interval.
-/

namespace PrimeFactors.QuotientStripTraceWidth
set_option exponentiation.threshold 4096

noncomputable def firstX (K high : ℝ) : ℤ := ⌈K/Real.sqrt high⌉
noncomputable def lastX (K low : ℝ) : ℤ := ⌊K/Real.sqrt low⌋

noncomputable def trace (K : ℝ) (a b : ℕ) (x : ℝ) := (a:ℝ)*x+(b:ℝ)*K^2/x
noncomputable def values (K low high : ℝ) (a b : ℕ) :=
  trace K a b '' Set.Icc (firstX K high:ℝ) (lastX K low:ℝ)
noncomputable def lowerTrace (K low high : ℝ) (a b : ℕ) : ℤ := ⌈sInf (values K low high a b)⌉
noncomputable def upperTrace (K low high : ℝ) (a b : ℕ) : ℤ := ⌊sSup (values K low high a b)⌋

/-- Clamp the stationary point to the rounded factor interval. A purely
reciprocal trace is minimized at the right endpoint. -/
noncomputable def minimizingX (K : ℝ) (a b : ℕ) (l h : ℝ) :=
  if a=0 then h else max l (min h (Real.sqrt ((b:ℝ)*K^2/a)))

private theorem comparison {K x y : ℝ} {a b : ℕ} (xp : 0<x) (xy : x≤y) :
    (((b:ℝ)*K^2≤a*x*y → trace K a b x≤trace K a b y) ∧
    ((a:ℝ)*x*y≤b*K^2 → trace K a b y≤trace K a b x)) := by
  have yp := xp.trans_le xy
  have factor : (trace K a b y-trace K a b x)*(x*y)=(y-x)*((a:ℝ)*x*y-b*K^2) := by
    unfold trace
    field_simp [xp.ne',yp.ne']
    ring
  constructor
  · intro le
    have sign := mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr le)
    rw [←factor] at sign
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left sign (mul_pos xp yp))
  · intro le
    have sign := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xy) (sub_nonpos.mpr le)
    rw [←factor] at sign
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left sign (mul_pos xp yp))

private theorem bounds_at {K l h x : ℝ} {a b : ℕ} (lp : 0<l) (lx : l≤x) (xh : x≤h) :
    trace K a b (minimizingX K a b l h)≤trace K a b x ∧
    trace K a b x≤max (trace K a b l) (trace K a b h) := by
  have xp := lp.trans_le lx
  have hp := xp.trans_le xh
  have an : (0:ℝ)≤a := by positivity
  have bn : (0:ℝ)≤(b:ℝ)*K^2 := by positivity
  constructor
  · by_cases zero : a=0
    · simp only [minimizingX,if_pos zero]
      apply (comparison xp xh).2
      simpa [zero] using bn
    have ap : (0:ℝ)<a := by exact_mod_cast Nat.pos_of_ne_zero zero
    let t := Real.sqrt ((b:ℝ)*K^2/a)
    have tp : 0≤t := Real.sqrt_nonneg _
    have stationary : (a:ℝ)*t^2=b*K^2 := by
      rw [show t^2=(b:ℝ)*K^2/a from Real.sq_sqrt (by positivity)]
      field_simp
    simp only [minimizingX,if_neg zero]
    change trace K a b (max l (min h t))≤_
    rcases le_total t l with small|large
    · rw [max_eq_left ((min_le_right h t).trans small)]
      apply (comparison lp lx).1
      have rel := mul_le_mul small (small.trans lx) tp lp.le
      nlinarith only [stationary,mul_le_mul_of_nonneg_left rel an]
    · rcases le_total h t with big|mid
      · rw [min_eq_left big,max_eq_right (lx.trans xh)]
        apply (comparison xp xh).2
        have rel := mul_le_mul (xh.trans big) big hp.le tp
        nlinarith only [stationary,mul_le_mul_of_nonneg_left rel an]
      · rw [min_eq_right mid,max_eq_right large]
        rcases le_total x t with left|right
        · apply (comparison xp left).2
          nlinarith only [stationary,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right left tp) an]
        · apply (comparison (lp.trans_le large) right).1
          nlinarith only [stationary,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left right tp) an]
  · by_cases side : (b:ℝ)*K^2≤a*x*h
    · exact ((comparison xp xh).1 side).trans (le_max_right ..)
    · apply le_trans _ (le_max_left ..)
      apply (comparison lp lx).2
      have rel := mul_le_mul_of_nonneg_right (lx.trans xh) xp.le
      nlinarith only [le_of_not_ge side,mul_le_mul_of_nonneg_left rel an]

/-- Compute the lower endpoint at the clipped stationary point and the upper
endpoint from the two values at the rounded factor endpoints. -/
theorem endpoint_formula {K low high : ℝ} (a b : ℕ)
    (pos : 0<(firstX K high:ℝ)) (order : firstX K high≤lastX K low) :
    let l : ℝ := firstX K high
    let h : ℝ := lastX K low
    lowerTrace K low high a b=⌈trace K a b (minimizingX K a b l h)⌉ ∧
    upperTrace K low high a b=⌊max (trace K a b l) (trace K a b h)⌋ := by
  intro l h
  have lh : l≤h := by
    change (firstX K high:ℝ)≤(lastX K low:ℝ)
    exact_mod_cast order
  have point : minimizingX K a b l h∈Set.Icc l h := by
    by_cases zero : a=0
    · simp [minimizingX,zero,lh]
    · simp only [minimizingX,if_neg zero,Set.mem_Icc]
      exact ⟨le_max_left ..,max_le lh (min_le_left ..)⟩
  have hit {t : ℝ} (inside : t∈Set.Icc l h) : trace K a b t∈values K low high a b :=
    ⟨t,inside,rfl⟩
  have lower : IsLeast (values K low high a b) (trace K a b (minimizingX K a b l h)) :=
    ⟨hit point,by rintro _ ⟨_,⟨tl,th⟩,rfl⟩; exact (bounds_at pos tl th).1⟩
  have upper : IsGreatest (values K low high a b) (max (trace K a b l) (trace K a b h)) := by
    have attained : max (trace K a b l) (trace K a b h)∈values K low high a b := by
      rcases le_total (trace K a b l) (trace K a b h) with inc|dec
      · rw [max_eq_right inc]; exact hit ⟨lh,le_rfl⟩
      · rw [max_eq_left dec]; exact hit ⟨le_rfl,lh⟩
    exact ⟨attained,by rintro _ ⟨_,⟨tl,th⟩,rfl⟩; exact (bounds_at pos tl th).2⟩
  exact ⟨congrArg Int.ceil lower.csInf_eq,congrArg Int.floor upper.csSup_eq⟩

private theorem unrounded {K low high : ℝ} (kp : 0<K)
    (one : 1≤low) (order : low≤high) (two : high≤2) :
    K*(high-low)≤6*(K/Real.sqrt low-K/Real.sqrt high) := by
  let u := Real.sqrt low
  let v := Real.sqrt high
  have up : 0<u := Real.sqrt_pos.mpr (by linarith)
  have vp : 0<v := Real.sqrt_pos.mpr (by linarith)
  have mono : u≤v := Real.sqrt_le_sqrt order
  have us : u^2=low := Real.sq_sqrt (by linarith)
  have vs : v^2=high := Real.sq_sqrt (by linarith)
  have vsmall : v≤3/2 := by nlinarith only [vs,two,sq_nonneg (v-3/2)]
  have uv : u*v≤2 := by nlinarith only [mul_le_mul_of_nonneg_right mono vp.le,vs,two]
  have sum : u+v≤3 := by linarith only [mono,vsmall]
  have bound := mul_le_mul uv sum (by positivity : 0≤u+v) (by norm_num : (0:ℝ)≤2)
  have gap : 0≤K/u-K/v := sub_nonneg.mpr (div_le_div_of_nonneg_left kp.le up mono)
  have identity : (K/u-K/v)*(u*v*(u+v))=K*(high-low) := by
    rw [←us,←vs]
    field_simp [up.ne',vp.ne']
    ring
  change _≤6*(K/u-K/v)
  rw [← identity]
  nlinarith only [mul_le_mul_of_nonneg_left bound gap]

private theorem x_bounds {K low high : ℝ} (kp : 0<K) (one : 1≤low)
    (order : low≤high) (two : high≤2) (room : 84≤K*(high-low)) :
    0<(firstX K high:ℝ) ∧ (lastX K low:ℝ)≤K ∧
    K*(high-low)≤7*((lastX K low:ℝ)-(firstX K high:ℝ)) := by
  have rp : 0<Real.sqrt high := Real.sqrt_pos.mpr (by linarith)
  have start := Int.le_ceil (K/Real.sqrt high)
  have stop := Int.floor_le (K/Real.sqrt low)
  have r1 : 1≤Real.sqrt low := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using one)
  have above := Int.ceil_lt_add_one (K/Real.sqrt high)
  have below := Int.lt_floor_add_one (K/Real.sqrt low)
  have ideal := unrounded kp one order two
  refine ⟨(div_pos kp rp).trans_le start,stop.trans (div_le_self kp.le r1),?_⟩
  unfold firstX lastX
  linarith only [above,below,ideal,room]

/-- The half second difference on any positive symmetric interval controls
the spread even if the minimum occurs between the sampled points. -/
theorem trace_spread {K l h bot top : ℝ} {a b : ℕ} (kp : 0<K)
    (lp : 0<l) (lh : l≤h) (hk : h≤K) (weights : 0<a+b)
    (leftLo : bot≤trace K a b l) (leftHi : trace K a b l≤top)
    (middleLo : bot≤trace K a b ((l+h)/2)) (rightHi : trace K a b h≤top) :
    (h-l)^2≤4*K*(top-bot) := by
  have hp := lp.trans_le lh
  have spread := sub_nonneg.mpr (leftLo.trans leftHi)
  by_cases no : b=0
  · subst b
    have one : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
    have f := mul_le_mul_of_nonneg_right one (sub_nonneg.mpr lh)
    simp only [trace,Nat.cast_zero,zero_mul,zero_div,add_zero] at leftLo rightHi
    have width : h-l≤top-bot := by nlinarith only [f,leftLo,rightHi]
    have bound := mul_le_mul (show h-l≤4*K by linarith) width (sub_nonneg.mpr lh) (by positivity : 0≤4*K)
    nlinarith only [bound]
  · have bp : (1:ℝ)≤b := by exact_mod_cast (show 1≤b by omega)
    have den : 0<2*l*h*(l+h) := by positivity
    have numer := mul_le_mul_of_nonneg_right bp (by positivity : 0≤K^2*(h-l)^2)
    have identity :
        ((trace K a b l+trace K a b h)/2-trace K a b ((l+h)/2))*(2*l*h*(l+h))=
          (b:ℝ)*K^2*(h-l)^2 := by
      unfold trace
      field_simp [lp.ne',hp.ne',(by positivity : l+h≠0)]
      ring
    have ceiling : (trace K a b l+trace K a b h)/2-trace K a b ((l+h)/2)≤top-bot := by
      linarith only [leftHi,rightHi,middleLo]
    have prod : l*h≤K*K := mul_le_mul (lh.trans hk) hk hp.le kp.le
    have db := mul_le_mul prod (show l+h≤K+K by linarith) (by positivity : 0≤l+h) (by positivity : 0≤K*K)
    have scale : 2*l*h*(l+h)≤4*K^3 := by nlinarith only [db]
    have upper := mul_le_mul_of_nonneg_right ceiling den.le
    have topBound := mul_le_mul_of_nonneg_left scale spread
    apply le_of_mul_le_mul_left (a:=K^2) _ (by positivity)
    nlinarith only [upper,topBound,numer,identity]

/-- For a bin in [1,2] of width δ with Kδ≥84, the span of the integer trace
is strictly greater than K δ²/196−2. Both endpoint roundings are included. -/
theorem rounded_width {K low high : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤low)
    (order : low≤high) (two : high≤2) (room : 84≤K*(high-low)) (weights : 0<a+b) :
    K*(high-low)^2/196-2<(upperTrace K low high a b:ℝ)-(lowerTrace K low high a b:ℝ) := by
  let l : ℝ := firstX K high
  let h : ℝ := lastX K low
  let V := values K low high a b
  obtain ⟨lp,hk,length⟩ := x_bounds kp one order two room
  change 0<l at lp
  change h≤K at hk
  change K*(high-low)≤7*(h-l) at length
  have lh : l≤h := by linarith only [length,room]
  have endmem (t : ℝ) (lo : l≤t) (hi : t≤h) : trace K a b t∈V :=
    ⟨t,⟨lo,hi⟩,rfl⟩
  have below : BddBelow V := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,⟨tl,_⟩,rfl⟩
    have tp : 0<t := lp.trans_le tl
    unfold trace
    positivity
  have above : BddAbove V := by
    refine ⟨(a:ℝ)*h+(b:ℝ)*K^2/l,?_⟩
    rintro _ ⟨t,⟨tl,th⟩,rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left th (by positivity))
      (div_le_div_of_nonneg_left (by positivity) lp tl)
  have main := trace_spread kp lp lh hk weights
    (csInf_le below (endmem l le_rfl lh)) (le_csSup above (endmem l le_rfl lh))
    (csInf_le below (endmem ((l+h)/2) (by linarith) (by linarith))) (le_csSup above (endmem h lh le_rfl))
  have sq := pow_le_pow_left₀ (show 0≤K*(high-low) by linarith only [room]) length 2
  have pre : K*(high-low)^2≤196*(sSup V-sInf V) := by
    apply le_of_mul_le_mul_left (a:=K) _ kp
    nlinarith only [sq,main]
  have bot := Int.ceil_lt_add_one (sInf V)
  have top := Int.lt_floor_add_one (sSup V)
  change _<(⌊sSup V⌋:ℝ)-(⌈sInf V⌉:ℝ)
  linarith only [pre,bot,top]

/-- Lower bounds for K and the ratio width give an integer trace-span guarantee.
The strict rounding inequality allows the budget to use W−1. -/
theorem width_from_bounds {K low high k δ : ℝ} {a b : ℕ} {W : ℤ}
    (kp : 0<k) (big : k≤K) (dp : 0<δ) (size : δ≤high-low)
    (one : 1≤low) (two : high≤2) (room : 84≤k*δ)
    (budget : (W:ℝ)-1≤k*δ^2/196-2) (weights : 0<a+b) :
    W≤upperTrace K low high a b-lowerTrace K low high a b := by
  have pos := kp.trans_le big
  have order : low≤high := by linarith only [dp,size]
  have wide := rounded_width pos one order two (room.trans (mul_le_mul big size dp.le pos.le)) weights
  have prod := mul_le_mul big (pow_le_pow_left₀ dp.le size 2) (sq_nonneg δ) pos.le
  have strict : (W:ℝ)-1<(upperTrace K low high a b:ℝ)-(lowerTrace K low high a b:ℝ) := by
    linarith only [wide,prod,budget]
  have integral : W-1<upperTrace K low high a b-lowerTrace K low high a b := by exact_mod_cast strict
  omega

/-- Any ratio interval of width at least 2⁻⁵⁰³ has trace span at least 667.
In particular, every residue modulo 64 has at least three representatives. -/
theorem precision_503 {K low high : ℝ} {a b : ℕ} (big : (2:ℝ)^1023≤K)
    (one : 1≤low) (two : high≤2) (size : 1/(2:ℝ)^503≤high-low) (weights : 0<a+b) :
    667≤upperTrace K low high a b-lowerTrace K low high a b := by
  exact width_from_bounds (by positivity) big (by positivity) size one two
    (by norm_num) (by norm_num) weights

/-- Any ratio interval of width at least 2⁻⁴⁹⁹ has trace span at least 171195,
enough to contain a full period of length 2·64·1021. -/
theorem precision_499 {K low high : ℝ} {a b : ℕ} (big : (2:ℝ)^1023≤K)
    (one : 1≤low) (two : high≤2) (size : 1/(2:ℝ)^499≤high-low) (weights : 0<a+b) :
    171195≤upperTrace K low high a b-lowerTrace K low high a b := by
  exact width_from_bounds (by positivity) big (by positivity) size one two
    (by norm_num) (by norm_num) weights

/-- Each of the 32 public ratio bins has an integer trace span of at least
2^1005 for every nonzero pair of nonnegative integer weights at this scale. -/
theorem all_bins {K : ℝ} (big : (2:ℝ)^1023≤K) {c a b : ℕ}
    (lc : 32≤c) (uc : c<64) (weights : 0<a+b) :
    (2:ℤ)^1005≤upperTrace K (c/32) ((c+1)/32) a b-lowerTrace K (c/32) ((c+1)/32) a b := by
  have low : (32:ℝ)≤c := by exact_mod_cast lc
  have high : (c:ℝ)≤63 := by exact_mod_cast (show c≤63 by omega)
  have width : ((c:ℝ)+1)/32-c/32=1/32 := by ring
  have kp : 0<K := (by positivity : (0:ℝ)<2^1023).trans_le big
  have room : 84≤K*(((c:ℝ)+1)/32-c/32) := by rw [width]; linarith only [big]
  have bound := rounded_width (low:=(c:ℝ)/32) (high:=((c:ℝ)+1)/32) kp
    (by linarith) (by linarith) (by linarith) room weights
  rw [width] at bound
  exact_mod_cast (show (2:ℝ)^1005≤(upperTrace K (c/32) ((c+1)/32) a b:ℝ)-
    (lowerTrace K (c/32) ((c+1)/32) a b:ℝ) by linarith only [bound,big])

/-- The product lower bound alone suffices, in particular for every 2048-bit
product. The trace uses the square of its exact real square root. -/
theorem full_width {N c a b : ℕ} (width : 2^2047≤N)
    (lc : 32≤c) (uc : c<64) (weights : 0<a+b) :
    let K := Real.sqrt N
    (2:ℤ)^1005≤upperTrace K (c/32) ((c+1)/32) a b-lowerTrace K (c/32) ((c+1)/32) a b := by
  apply all_bins _ lc uc weights
  apply Real.le_sqrt_of_sq_le
  exact (by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast width)

/-- On any of the 32 bins, the full two-dimensional fixed divisor accepts
every residue pair already compatible with a target coprime to m. The bound
on m includes all fixed small wheels used in the finite comparison. -/
theorem full_box_content {N c a b u v : ℕ} {m x₀ y₀ : ℤ}
    (width : 2^2047≤N) (lc : 32≤c) (uc : c<64)
    (unit : ((a:ℤ)*v-b*u)^2=1) (mp : 0<m) (wheel : 3*m-1≤(2:ℤ)^1005)
    (cop : Int.gcd m N=1) (compatible : x₀*y₀ ≡ (N:ℤ) [ZMOD m]) :
    let K := Real.sqrt N
    let low : ℝ := c/32
    let high : ℝ := (c+1)/32
    let zl := lowerTrace K low high a b
    let zh := upperTrace K low high a b
    let wl := lowerTrace K low high u v
    let wh := upperTrace K low high u v
    let rz := (a:ℤ)*x₀+b*y₀
    let rw := (u:ℤ)*x₀+v*y₀
    let z := QuotientStripResidueRectangle.first m rz zl
    let w := QuotientStripResidueRectangle.first m rw wl
    let g := QuotientStripTraceContent.alignedContent a b u v m rz rw zl zh wl wh
    g=m.natAbs ∧ (g:ℤ)∣(N:ℤ)-QuotientStripIntegerExtrema.form (u*v) (a*b) (a*v+b*u) z w := by
  have p : 0<a+b := by
    by_contra! no
    have az : a=0 := by omega
    have bz : b=0 := by omega
    simp [az,bz] at unit
  have q : 0<u+v := by
    by_contra! no
    have uz : u=0 := by omega
    have vz : v=0 := by omega
    simp [uz,vz] at unit
  exact QuotientStripTraceContent.wide_lanes unit mp cop compatible
    (wheel.trans (full_width width lc uc p)) (wheel.trans (full_width width lc uc q))

end PrimeFactors.QuotientStripTraceWidth
