import PrimeFactors.QuotientStripRectangleExtrema

/-!
# Exact integer maxima for two trace intervals

For a unimodular pair of weighted sums the inverse-coordinate product is
`S*z*w - A*z² - B*w²`. At an integer point above a proposed bound, a
forward unit move along at least one axis stays above it whenever
`A*zh+B*wh ≤ 2*T`. Clipping an integer vertex on each far edge then gives
the exact integer maximum. Without that guard, either factor can still be
increased by a move along a column of the weight matrix.
-/

namespace PrimeFactors.QuotientStripIntegerExtrema
open Finset QuotientStripNeighborCertificate

/-- Quadratic product in the two trace coordinates. -/
def form (A B S z w : ℤ) := S*z*w-A*z^2-B*w^2
def axis (A L t : ℤ) := L*t-A*t^2
def vertex (A L lo hi : ℤ) := max lo (min hi ((L+A)/(2*A)))

theorem vertex_max {A L lo hi t : ℤ} (ap : 0<A) (lo' : lo≤t) (hi' : t≤hi) :
    axis A L t≤axis A L (vertex A L lo hi) := by
  let c := (L+A)/(2*A)
  let j := vertex A L lo hi
  have den : 0<2*A := by omega
  have flo : c*(2*A)≤L+A := Int.ediv_mul_le _ den.ne'
  have fhi : L+A<(c+1)*(2*A) := Int.lt_ediv_add_one_mul_self _ den
  have go {t j : ℤ} (tj : t<j) (left : j≤c) : axis A L t≤axis A L j := by
    have sum : j+t≤2*c-1 := by omega
    have mul := mul_le_mul_of_nonneg_left sum ap.le
    have up : 0≤L-A*(j+t) := by linarith only [mul,flo]
    unfold axis
    nlinarith only [mul_nonneg (sub_nonneg.mpr tj.le) up]
  have back {t j : ℤ} (jt : j<t) (right : c≤j) : axis A L t≤axis A L j := by
    have sum : 2*c+1≤j+t := by omega
    have mul := mul_le_mul_of_nonneg_left sum ap.le
    have down : 0≤A*(j+t)-L := by linarith only [mul,fhi]
    unfold axis
    nlinarith only [mul_nonneg (sub_nonneg.mpr jt.le) down]
  change axis A L t≤axis A L j
  have repr : j=max lo (min hi c) := rfl
  rcases lt_trichotomy t j with tj|same|jt
  · apply go tj
    rcases le_total (min hi c) lo with le|le
    · rw [max_eq_left le] at repr
      omega
    · rw [max_eq_right le] at repr
      exact repr.trans_le (min_le_right ..)
  · rw [same]
  · apply back jt
    have lower := (le_max_right lo (min hi c)).trans_eq repr.symm
    rcases le_total hi c with hc|ch
    · rw [min_eq_left hc] at lower
      omega
    · rwa [min_eq_right ch] at lower

/-- An integer maximizer of the one-coordinate parabola, including an affine edge. -/
def peakAt (A L lo hi : ℤ) :=
  if A=0 then (if 0≤L then hi else lo) else vertex A L lo hi

theorem peak_max {A L lo hi t : ℤ} (an : 0≤A) (tl : lo≤t) (th : t≤hi) :
    axis A L t≤axis A L (peakAt A L lo hi) := by
  by_cases zero : A=0
  · subst A
    by_cases ln : 0≤L
    · simpa [peakAt,axis,ln] using mul_le_mul_of_nonneg_left th ln
    · simpa [peakAt,axis,ln] using mul_le_mul_of_nonpos_left tl (le_of_not_ge ln)
  · simpa [peakAt,zero] using vertex_max (L:=L) (lt_of_le_of_ne an (Ne.symm zero)) tl th

theorem peak_mem {A L lo hi : ℤ} (order : lo≤hi) : lo≤peakAt A L lo hi ∧ peakAt A L lo hi≤hi := by
  unfold peakAt vertex
  split_ifs <;> omega

def edgeMax (A B S zl zh wl wh : ℤ) := max
  (form A B S zh (peakAt B (S*zh) wl wh))
  (form A B S (peakAt A (S*wh) zl zh) wh)

private theorem right_le {A B S zl zh wl wh w : ℤ} (bn : 0≤B) (wl' : wl≤w) (wh' : w≤wh) :
    form A B S zh w≤edgeMax A B S zl zh wl wh := by
  apply le_trans _ (le_max_left ..)
  have h := peak_max (L:=S*zh) bn wl' wh'
  unfold form axis at *
  linarith only [h]

private theorem top_le {A B S zl zh wl wh z : ℤ} (an : 0≤A) (zl' : zl≤z) (zh' : z≤zh) :
    form A B S z wh≤edgeMax A B S zl zh wl wh := by
  apply le_trans _ (le_max_right ..)
  have h := peak_max (L:=S*wh) an zl' zh'
  unfold form axis at *
  linarith only [h]

private theorem escape {A B S z w zh wh T : ℤ} (A0 : 0≤A) (B0 : 0≤B)
    (z0 : 0≤z) (w0 : 0≤w) (zhigh : z≤zh) (whigh : w≤wh)
    (threshold : A*zh+B*wh≤2*T) (over : T<form A B S z w) :
    T<form A B S (z+1) w ∨ T<form A B S z (w+1) := by
  by_contra! both
  have dz : S*w-2*A*z<A := by unfold form at *; nlinarith only [both.1,over]
  have dw : S*z-2*B*w<B := by unfold form at *; nlinarith only [both.2,over]
  have e := add_le_add (mul_le_mul_of_nonneg_left dz.le z0) (mul_le_mul_of_nonneg_left dw.le w0)
  have hi := add_le_add (mul_le_mul_of_nonneg_left zhigh A0) (mul_le_mul_of_nonneg_left whigh B0)
  unfold form at over
  nlinarith only [threshold,e,hi,over]

/-- If both integer far edges obey the threshold and the Euler guard holds,
the whole positive-coordinate integer rectangle obeys the threshold. -/
theorem integer_edges {A B S zl zh wl wh T : ℤ} (A0 : 0≤A) (B0 : 0≤B) (zp : 0≤zl) (wp : 0≤wl)
    (threshold : A*zh+B*wh≤2*T)
    (right : ∀ w, wl≤w → w≤wh → form A B S zh w≤T)
    (top : ∀ z, zl≤z → z≤zh → form A B S z wh≤T)
    {z w : ℤ} (zlo : zl≤z) (zhi : z≤zh) (wlo : wl≤w) (whi : w≤wh) :
    form A B S z w≤T := by
  classical
  let V := ((Icc zl zh) ×ˢ (Icc wl wh)).filter fun P : ℤ×ℤ => T<form A B S P.1 P.2
  have mem {z w : ℤ} : (z,w)∈V ↔ zl≤z ∧ z≤zh ∧ wl≤w ∧ w≤wh ∧ T<form A B S z w := by
    simp only [V,mem_filter,mem_product,mem_Icc,and_assoc]
  apply le_of_not_gt
  intro hit
  obtain ⟨P,pm,maximal⟩ := V.exists_max_image (fun p => p.1+p.2) ⟨(z,w),mem.mpr ⟨zlo,zhi,wlo,whi,hit⟩⟩
  obtain ⟨x,y⟩ := P
  obtain ⟨xl,xh,yl,yh,over⟩ := mem.mp pm
  have xt : x<zh := lt_of_le_of_ne xh (fun eq => (not_le_of_gt over) (eq ▸ right y yl yh))
  have yt : y<wh := lt_of_le_of_ne yh (fun eq => (not_le_of_gt over) (eq ▸ top x xl xh))
  rcases escape A0 B0 (zp.trans xl) (wp.trans yl) xh yh threshold over with inc|inc
  · have h := maximal (x+1,y) (mem.mpr ⟨by omega,by omega,yl,yh,inc⟩)
    dsimp only at h
    omega
  · have h := maximal (x,y+1) (mem.mpr ⟨xl,xh,by omega,by omega,inc⟩)
    dsimp only at h
    omega

/-- An explicit far-edge point attains the maximum of the entire integer
rectangle when the guard holds at the computed two-edge value. -/
theorem exact_max {A B S zl zh wl wh : ℤ} (an : 0≤A) (bn : 0≤B)
    (zp : 0≤zl) (wp : 0≤wl) (zo : zl≤zh) (wo : wl≤wh)
    (guard : A*zh+B*wh≤2*edgeMax A B S zl zh wl wh) :
    (∃ z w, zl≤z ∧ z≤zh ∧ wl≤w ∧ w≤wh ∧ (z=zh ∨ w=wh) ∧
      form A B S z w=edgeMax A B S zl zh wl wh) ∧
    ∀ z w, zl≤z → z≤zh → wl≤w → w≤wh → form A B S z w≤edgeMax A B S zl zh wl wh := by
  constructor
  · let x := peakAt A (S*wh) zl zh
    let y := peakAt B (S*zh) wl wh
    have xb := peak_mem (A:=A) (L:=S*wh) zo
    have yb := peak_mem (A:=B) (L:=S*zh) wo
    rcases le_total (form A B S x wh) (form A B S zh y) with left|right
    · exact ⟨zh,y,zo,le_rfl,yb.1,yb.2,Or.inl rfl,(max_eq_left left).symm⟩
    · exact ⟨x,wh,xb.1,xb.2,wo,le_rfl,Or.inr rfl,(max_eq_right right).symm⟩
  · intro z w zl' zh' wl' wh'
    exact integer_edges an bn zp wp guard (fun _ => right_le bn) (fun _ => top_le an) zl' zh' wl' wh'

/-- Specialization of the quadratic to the inverse coordinates of two unimodular sums. -/
theorem coord_product {a b u v : ℤ} (unit : (a*v-b*u)^2=1) (z w : ℤ) :
    coordX a b u v z w*coordY a b u v z w=form (u*v) (a*b) (a*v+b*u) z w := by
  unfold coordX coordY form
  linear_combination (v*z-b*w)*(a*w-u*z)*unit

/-- A positive maximizing point cannot lie below *both* upper-edge strips
cut out by either column of the unimodular weight matrix. -/
theorem column_strip {a b u v z w zh wh : ℤ} (unit : (a*v-b*u)^2=1)
    (xpos : 0<coordX a b u v z w) (ypos : 0<coordY a b u v z w)
    (a0 : 0≤a) (b0 : 0≤b) (u0 : 0≤u) (v0 : 0≤v)
    (maximal : ∀ z' w', z≤z' → z'≤zh → w≤w' → w'≤wh →
      coordX a b u v z' w'*coordY a b u v z' w' ≤
        coordX a b u v z w*coordY a b u v z w) :
    (zh<z+a ∨ wh<w+u) ∧ (zh<z+b ∨ wh<w+v) := by
  let x := coordX a b u v z w
  let y := coordY a b u v z w
  obtain ⟨first,second⟩ := inverse unit z w
  change a*x+b*y=z at first
  change u*x+v*y=w at second
  constructor
  · by_contra! fits
    have cand := maximal (z+a) (w+u) (by omega) fits.1 (by omega) fits.2
    have rz : a*(x+1)+b*y=z+a := by linarith only [first]
    have rw' : u*(x+1)+v*y=w+u := by linarith only [second]
    obtain ⟨newx,newy⟩ := recovers unit (x+1) y
    rw [rz,rw'] at newx newy
    rw [newx,newy] at cand
    change (x+1)*y≤x*y at cand
    change 0<y at ypos
    nlinarith only [ypos,cand]
  · by_contra! fits
    have cand := maximal (z+b) (w+v) (by omega) fits.1 (by omega) fits.2
    have rz : a*x+b*(y+1)=z+b := by linarith only [first]
    have rw' : u*x+v*(y+1)=w+v := by linarith only [second]
    obtain ⟨newx,newy⟩ := recovers unit x (y+1)
    rw [rz,rw'] at newx newy
    rw [newx,newy] at cand
    change x*(y+1)≤x*y at cand
    change 0<x at xpos
    nlinarith only [xpos,cand]


/-- The interior maximum of this positive rectangle is 7×13. Both integer
far edges are strictly lower. -/
theorem inside_control :
    (∀ z w : ℤ, 73≤z → z≤75 → 26≤w → w≤28 →
      0<coordX 5 3 2 1 z w ∧ 0<coordY 5 3 2 1 z w ∧
      (form 2 15 11 z w≤91) ∧ (form 2 15 11 z w=91 ↔ z=74 ∧ w=27)) ∧
    edgeMax 2 15 11 73 75 26 28=90 ∧ coordX 5 3 2 1 74 27=7 ∧ coordY 5 3 2 1 74 27=13 := by
  refine ⟨?_,by decide,by decide,by decide⟩
  intro z w zl zh wl wh
  interval_cases z <;> interval_cases w <;> decide

/-- Exact integer test on one of the forty public synthetic semiprimes. -/
theorem exact_control {z w : ℤ} (zl : 101958≤z) (zh : z≤101961) (wl : 15774≤w) (wh : w≤15790)
    (modular : coordX 7 6 1 1 z w*coordY 7 6 1 1 z w ≡ 61876949 [ZMOD 4271]) :
    coordX 7 6 1 1 z w*coordY 7 6 1 1 z w=61876949 := by
  apply exact_of_modEq (by decide : (0:ℤ)<4271) modular
  · have hr : (61876949:ℝ)-4271<QuotientStripRectangleExtrema.product 7 6 1 1 z w := by
      apply QuotientStripRectangleExtrema.corners (zl:=101958) (zh:=101961) (wl:=15774) (wh:=15790)
        (by norm_num) (by norm_num) (by exact_mod_cast zl) (by exact_mod_cast zh)
        (by exact_mod_cast wl) (by exact_mod_cast wh) <;> norm_num [QuotientStripRectangleExtrema.product]
    unfold QuotientStripRectangleExtrema.product at hr
    rw [coord_product (by decide : ((7:ℤ)*1-6*1)^2=1)]
    unfold form
    have cast : (61876949:ℤ)-4271<(1*z-6*w)*(7*w-1*z) := by exact_mod_cast hr
    linarith only [cast]
  · rw [coord_product (by decide : ((7:ℤ)*1-6*1)^2=1)]
    have hi := (exact_max (A:=1) (B:=42) (S:=13) (zl:=101958) (zh:=101961) (wl:=15774) (wh:=15790)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2 z w zl zh wl wh
    exact hi.trans_lt (by decide)

/-- The auxiliary prime was selected from the interval of thresholds where
integral rounding helps. A real far-edge point exceeds N+4271. -/
theorem control_witness :
    coordX 7 6 1 1 101959 15786=7243 ∧ coordY 7 6 1 1 101959 15786=8543 ∧
    7243*8543=(61876949:ℤ) ∧ edgeMax 1 42 13 101958 101961 15774 15790=61881219 ∧
    (15774:ℝ)≤441831/28 ∧ (441831:ℝ)/28≤15790 ∧
    61876949+4271 < QuotientStripRectangleExtrema.product 7 6 1 1 101961 (441831/28) := by
  exact ⟨by decide,by decide,by decide,by decide,by norm_num,by norm_num,
    by norm_num [QuotientStripRectangleExtrema.product]⟩

end PrimeFactors.QuotientStripIntegerExtrema
