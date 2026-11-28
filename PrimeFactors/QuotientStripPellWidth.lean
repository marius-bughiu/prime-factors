import PrimeFactors.QuotientStripTraceWidth
import PrimeFactors.JointSquareRootPhase

/-!
# Trace widths at the ratio √2

The endpoint difference of a weighted trace on a geometrically centered
factor interval measures the error of the rational slope of its weights.
A trace that nearly cancels this difference still has curvature proportional
to the reciprocal weight. When the ratio endpoints multiply to two, the
integer norm of the weight error combines these estimates into a lower bound
proportional to the square root of the product times the width to the power
three halves. An inner interval with the same geometric center accommodates
the inward rounding of the public bounds.
-/

namespace PrimeFactors.QuotientStripPellWidth
open QuotientStripTraceWidth

/-- Curvature remembers the full integer reciprocal coefficient. -/
theorem curvature {K l h bot top : ℝ} {a b : ℕ} (kp : 0<K) (lp : 0<l) (lh : l≤h) (hk : h≤K)
    (range : ∀ x ∈ Set.Icc l h, bot≤trace K a b x ∧ trace K a b x≤top) :
    (b:ℝ)*(h-l)^2≤4*K*(top-bot) := by
  have hp := lp.trans_le lh
  have fl := range l ⟨le_rfl,lh⟩
  have fh := range h ⟨lh,le_rfl⟩
  have fm := range ((l+h)/2) ⟨by linarith,by linarith⟩
  have spread := sub_nonneg.mpr (fl.1.trans fl.2)
  have den : 0<2*l*h*(l+h) := by positivity
  have identity :
      ((trace K a b l+trace K a b h)/2-trace K a b ((l+h)/2))*(2*l*h*(l+h))=
        (b:ℝ)*K^2*(h-l)^2 := by
    unfold trace
    field_simp [lp.ne',hp.ne',(by positivity : l+h≠0)]
    ring
  have ceiling : (trace K a b l+trace K a b h)/2-trace K a b ((l+h)/2)≤top-bot := by
    linarith only [fl.2,fh.2,fm.1]
  have prod : l*h≤K*K := mul_le_mul (lh.trans hk) hk hp.le kp.le
  have db := mul_le_mul prod (show l+h≤K+K by linarith) (by positivity : 0≤l+h) (by positivity : 0≤K*K)
  have scale : 2*l*h*(l+h)≤4*K^3 := by nlinarith only [db]
  have upper := mul_le_mul_of_nonneg_right ceiling den.le
  have topBound := mul_le_mul_of_nonneg_left scale spread
  apply le_of_mul_le_mul_left (a:=K^2) _ (by positivity)
  nlinarith only [upper,topBound,identity]

/-- With denominator at most 3/r the signed coefficient error is at least r/12. -/
theorem unsmall {a b : ℕ} (weights : 0<a+b) {r : ℝ} (rp : 0≤r) (rs : r≤1)
    (low : (b:ℝ)*r≤3) : r≤12*|(a:ℝ)-Real.sqrt 2*b| := by
  have t : Real.sqrt 2≤2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have bn : (0:ℝ)≤b := by positivity
  have ab := abs_nonneg ((a:ℝ)-Real.sqrt 2*b)
  by_cases near : a≤2*b
  · have bp : b≠0 := by omega
    have q := JointSquareRootPhase.frequency_norm (a:ℤ) (-(b:ℤ)) (by exact_mod_cast neg_ne_zero.mpr (Nat.cast_ne_zero.mpr bp : (b:ℤ)≠0))
    simp only [Int.cast_neg,Int.cast_natCast,mul_neg,←sub_eq_add_neg,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg a : 0≤(a:ℝ)),abs_of_nonneg bn] at q
    have near' : (a:ℝ)≤2*b := by exact_mod_cast near
    have sm : ((a:ℝ)+Real.sqrt 2*b)*r≤12 := calc
      _ ≤ (4*(b:ℝ))*r := mul_le_mul_of_nonneg_right (by linarith only [near',mul_le_mul_of_nonneg_right t bn]) rp
      _ ≤ _ := by linarith only [low]
    nlinarith only [mul_le_mul_of_nonneg_right q rp,mul_le_mul_of_nonneg_left sm ab]
  · have far : 2*(b:ℝ)+1≤a := by exact_mod_cast (show 2*b+1≤a by omega)
    have plain := le_abs_self ((a:ℝ)-Real.sqrt 2*b)
    linarith only [far,rs,plain,mul_le_mul_of_nonneg_right t bn]

/-- The use of only an inner centered interval makes the estimate applicable
to either unrounded or inward-rounded factor endpoints. -/
theorem centered_spread {K l h bot top r : ℝ} {a b : ℕ}
    (kp : 0<K) (lp : 0<l) (lh : l≤h) (hk : h≤K) (center : Real.sqrt 2*(l*h)=K^2)
    (rp : 0≤r) (rs : r≤1) (room : K*r^2≤8*(h-l)) (weights : 0<a+b)
    (range : ∀ x ∈ Set.Icc l h, bot≤trace K a b x ∧ trace K a b x≤top) :
    K*r^3≤96*(top-bot) := by
  have hp := lp.trans_le lh
  have wl := range l ⟨le_rfl,lh⟩
  have wh := range h ⟨lh,le_rfl⟩
  have nonneg := sub_nonneg.mpr (wl.1.trans wl.2)
  have identity : trace K a b h-trace K a b l=(h-l)*((a:ℝ)-Real.sqrt 2*b) := by
    unfold trace
    rw [←center]
    field_simp [lp.ne',hp.ne']
    ring
  have E : (h-l)*|(a:ℝ)-Real.sqrt 2*b|≤top-bot := by
    have gap : |trace K a b h-trace K a b l|≤top-bot :=
      abs_le.mpr ⟨by linarith only [wl.2,wh.1],by linarith only [wl.1,wh.2]⟩
    rwa [identity,abs_mul,abs_of_nonneg (sub_nonneg.mpr lh)] at gap
  rcases le_total ((b:ℝ)*r) 3 with low|high
  · have gap := unsmall weights rp rs low
    have big := mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr lh)
    nlinarith only [big,E,mul_le_mul_of_nonneg_right room rp]
  · have c := curvature kp lp lh hk range
    have sq := pow_le_pow_left₀ (by positivity : 0≤K*r^2) room 2
    have bound := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg b : 0≤(b:ℝ))
    have q := mul_le_mul_of_nonneg_left high (by positivity : 0≤K^2*r^3)
    apply le_of_mul_le_mul_left (a:=K) _ kp
    nlinarith only [q,bound,c,mul_nonneg kp.le nonneg]

open private PrimeFactors.QuotientStripTraceWidth.unrounded
  PrimeFactors.QuotientStripTraceWidth.bounds_at from PrimeFactors.QuotientStripTraceWidth

private theorem geometry {K low high : ℝ} (kp : 0<K) (one : 1≤low) (order : low≤high)
    (two : high≤2) :
    let L := K/Real.sqrt high
    let U := K/Real.sqrt low
    0<L ∧ L≤U ∧ U≤2*L ∧ U≤K ∧ Real.sqrt (low*high)*(L*U)=K^2 ∧ K*(high-low)≤6*(U-L) := by
  intro L U
  have lp : 0<Real.sqrt low := Real.sqrt_pos.mpr (by linarith)
  have hp : 0<Real.sqrt high := Real.sqrt_pos.mpr (by linarith)
  have mono := Real.sqrt_le_sqrt order
  have low' : 1≤Real.sqrt low := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using one)
  have high' : Real.sqrt high≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have uk : U≤K := div_le_self kp.le low'
  have kl : K≤2*L := by
    change _≤2*(K/Real.sqrt high)
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left high' kp.le]
  have center' : Real.sqrt low*Real.sqrt high=Real.sqrt (low*high) := by
    rw [←Real.sqrt_mul (by linarith : 0≤low)]
  refine ⟨div_pos kp hp,div_le_div_of_nonneg_left kp.le lp mono,uk.trans kl,uk,?_,
    PrimeFactors.QuotientStripTraceWidth.unrounded kp one order two⟩
  dsimp only [L,U]
  rw [←center']
  field_simp [lp.ne',hp.ne']
  ring

/-- Across the whole unrounded positive factor interval, every enclosing
trace range satisfies the three-halves lower bound, with no scale cutoff. -/
theorem unrounded_real {K low high bot top : ℝ} {a b : ℕ} (kp : 0<K)
    (one : 1≤low) (order : low<high) (two : high≤2) (center : low*high=2)
    (weights : 0<a+b)
    (cover : ∀ x∈Set.Icc (K/Real.sqrt high) (K/Real.sqrt low), bot≤trace K a b x ∧ trace K a b x≤top) :
    K*(high-low)*Real.sqrt (high-low)≤96*(top-bot) := by
  obtain ⟨lp,lh,_,hk,match',length⟩ := geometry kp one order.le two
  let r := Real.sqrt (high-low)
  have rp : 0≤r := Real.sqrt_nonneg _
  have sq : r^2=high-low := Real.sq_sqrt (sub_nonneg.mpr order.le)
  have small : r≤1 := by nlinarith only [sq,one,two,sq_nonneg (r-1)]
  rw [center] at match'
  have pre := centered_spread kp lp lh hk match' rp small
    (by rw [sq]; linarith only [length,lh]) weights cover
  calc K*(high-low)*r = K*r^3 := by rw [←sq]; ring
       _ ≤ _ := pre

/-- Remove a small strip from each endpoint while keeping the product
of the two endpoints unchanged. Both new endpoints lie inside the inward
integer rounding of the old interval. -/
private theorem center_inside {L U : ℝ} (lp : 0<L) (compare : U≤2*L) (length : 12≤U-L) :
    ∃ l h : ℝ, 0<l ∧ l≤h ∧ (⌈L⌉:ℝ)≤l ∧ h≤(⌊U⌋:ℝ) ∧ l*h=L*U ∧ 3*(U-L)≤4*(h-l) := by
  let l := L+(U-L)/12
  let h := L*U/l
  have delta : 12*(l-L)=U-L := by dsimp [l]; ring
  have pos : 0<l := by linarith only [delta,length,lp]
  have near : 0≤l-L := by linarith only [delta,length]
  have lim : l≤U := by linarith only [delta,length]
  have above : U≤2*l := by linarith only [near,compare]
  have prod : l*h=L*U := by dsimp [h]; field_simp
  have gap : l-L≤U-h := by
    apply le_of_mul_le_mul_left (a:=l) _ pos
    nlinarith only [mul_le_mul_of_nonneg_right lim near,prod]
  have cap : U-h≤2*(l-L) := by
    apply le_of_mul_le_mul_left (a:=l) _ pos
    nlinarith only [mul_le_mul_of_nonneg_right above near,prod]
  refine ⟨l,h,pos,by linarith only [cap,delta,length],
    by linarith only [Int.ceil_lt_add_one L,delta,length],
    by linarith only [Int.lt_floor_add_one U,gap,delta,length],
    prod,by linarith only [delta,cap]⟩

/-- Any rounded factor domain of sufficient length contains a concentric
real interval with substantial width. The exact product of its endpoints
preserves the slope √(low·high) of the endpoint quotient difference. -/
theorem rounded_center {K low high : ℝ} (kp : 0<K) (one : 1≤low) (order : low≤high)
    (two : high≤2) (room : 72≤K*(high-low)) :
    ∃ l h : ℝ, (firstX K high:ℝ)≤l ∧ h≤(lastX K low:ℝ) ∧ 0<l ∧ l≤h ∧ h≤K ∧
      Real.sqrt (low*high)*(l*h)=K^2 ∧ K*(high-low)≤8*(h-l) := by
  let L := K/Real.sqrt high
  let U := K/Real.sqrt low
  obtain ⟨lp,_,double,hk,center',length⟩ := geometry kp one order two
  obtain ⟨l,h,pos,order',li,ui,prod,len⟩ := center_inside lp double (by linarith only [length,room])
  refine ⟨l,h,li,ui,pos,order',(ui.trans (Int.floor_le U)).trans hk,?_,?_⟩
  · rw [prod]; exact center'
  · linarith only [length,len]

private theorem envelope {K low high l h : ℝ} (a b : ℕ) (kp : 0<K) (hp : 0<high)
    (li : (firstX K high:ℝ)≤l) (lh : l≤h) (ui : h≤(lastX K low:ℝ)) :
    ∃ bot top : ℝ, lowerTrace K low high a b=⌈bot⌉ ∧ upperTrace K low high a b=⌊top⌋ ∧
      ∀ x∈Set.Icc l h, bot≤trace K a b x ∧ trace K a b x≤top := by
  let L : ℝ := firstX K high
  let U : ℝ := lastX K low
  have lp : 0<L := (div_pos kp (Real.sqrt_pos.mpr hp)).trans_le (Int.le_ceil _)
  have ends : (firstX K high:ℝ)≤(lastX K low:ℝ) := li.trans (lh.trans ui)
  have answer := endpoint_formula a b lp (by exact_mod_cast ends : firstX K high≤lastX K low)
  refine ⟨trace K a b (minimizingX K a b L U),max (trace K a b L) (trace K a b U),answer.1,answer.2,?_⟩
  intro x mem
  exact PrimeFactors.QuotientStripTraceWidth.bounds_at lp (li.trans mem.1) (mem.2.trans ui)

/-- A bound on the integer trace span gives simultaneous constraints on the
reciprocal weight and the error from the bin's geometric mean slope. -/
theorem rounded_budget {K low high C : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤low)
    (order : low≤high) (two : high≤2) (room : 72≤K*(high-low))
    (cap : (upperTrace K low high a b:ℝ)-(lowerTrace K low high a b:ℝ)+2≤C) :
    (b:ℝ)*K*(high-low)^2<256*C ∧ K*(high-low)*|(a:ℝ)-Real.sqrt (low*high)*b|<8*C := by
  obtain ⟨l,h,li,ui,pos,lh,hk,center,len⟩ := rounded_center kp one order two room
  obtain ⟨bot,top,bottom,upper,cover⟩ := envelope a b kp (by linarith) li lh ui
  have bound : top-bot<C := by
    rw [bottom,upper] at cap
    linarith only [cap,Int.ceil_lt_add_one bot,Int.lt_floor_add_one top]
  have c := curvature kp pos lh hk cover
  have sq := pow_le_pow_left₀ (mul_nonneg kp.le (sub_nonneg.mpr order)) len 2
  have mass := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg b : 0≤(b:ℝ))
  have fh := cover h ⟨lh,le_rfl⟩
  have fl := cover l ⟨le_rfl,lh⟩
  have hp := pos.trans_le lh
  have gap : trace K a b h-trace K a b l=(h-l)*((a:ℝ)-Real.sqrt (low*high)*b) := by
    unfold trace
    rw [←center]
    field_simp [pos.ne',hp.ne']
    ring
  have useful : |trace K a b h-trace K a b l|≤top-bot :=
    abs_le.mpr ⟨by linarith only [fl.2,fh.1],by linarith only [fl.1,fh.2]⟩
  rw [gap,abs_mul,abs_of_nonneg (sub_nonneg.mpr lh)] at useful
  constructor
  · apply lt_of_mul_lt_mul_left (a:=K) _ kp.le
    nlinarith only [c,mass,mul_lt_mul_of_pos_left bound kp]
  · nlinarith only [useful,bound,mul_le_mul_of_nonneg_right len (abs_nonneg ((a:ℝ)-Real.sqrt (low*high)*b))]

/-- With at most one rounded integer trace, both the reciprocal coefficient
and the signed mismatch from the bin's geometric mean are constrained. -/
theorem one_trace {K low high : ℝ} {a b : ℕ} (kp : 0<K) (one : 1≤low) (order : low≤high)
    (two : high≤2) (room : 72≤K*(high-low)) (unique : upperTrace K low high a b≤lowerTrace K low high a b) :
    (b:ℝ)*K*(high-low)^2<512 ∧ K*(high-low)*|(a:ℝ)-Real.sqrt (low*high)*b|<16 := by
  have cap : (upperTrace K low high a b:ℝ)-(lowerTrace K low high a b:ℝ)+2≤2 := by
    have le : (upperTrace K low high a b:ℝ)≤(lowerTrace K low high a b:ℝ) := by exact_mod_cast unique
    linarith only [le]
  obtain ⟨left,right⟩ := rounded_budget kp one order two room cap
  exact ⟨by linarith only [left],by linarith only [right]⟩

/-- The lower bound survives the inward integer rounding of both the
factor domain and the resulting trace bounds, losing two trace units. -/
theorem rounded {K low high : ℝ} {a b : ℕ} (kp : 0<K)
    (one : 1≤low) (order : low<high) (two : high≤2) (center : low*high=2)
    (room : 72≤K*(high-low)) (weights : 0<a+b) :
    K*(high-low)*Real.sqrt (high-low)/96-2<
      (upperTrace K low high a b:ℝ)-(lowerTrace K low high a b:ℝ) := by
  obtain ⟨l,h,li,ui,pos,order',final,match',len⟩ := rounded_center kp one order.le two room
  obtain ⟨bot,top,bottom,upper,whole⟩ := envelope a b kp (by linarith) li order' ui
  rw [center] at match'
  let r := Real.sqrt (high-low)
  have rp : 0≤r := Real.sqrt_nonneg _
  have sq : r^2=high-low := Real.sq_sqrt (sub_nonneg.mpr order.le)
  have small : r≤1 := by nlinarith only [sq,one,two,sq_nonneg (r-1)]
  have pre := centered_spread kp pos order' final match' rp small
    (by rwa [sq]) weights whole
  rw [bottom,upper]
  change K*(high-low)*r/96-2<_
  rw [←sq]
  linarith only [pre,Int.ceil_lt_add_one bot,Int.lt_floor_add_one top]

set_option exponentiation.threshold 4096 in
/-- Every trace spans at least four integer steps on the centered full-size
family with ratio width at least 2^-676. -/
theorem precision_676 {K low high : ℝ} {a b : ℕ} (big : (2:ℝ)^1023≤K)
    (one : 1≤low) (two : high≤2) (center : low*high=2) (size : 1/(2:ℝ)^676≤high-low)
    (weights : 0<a+b) : 4≤upperTrace K low high a b-lowerTrace K low high a b := by
  have dp : 0<high-low := (by positivity : (0:ℝ)<1/2^676).trans_le size
  have kp : 0<K := (by positivity : (0:ℝ)<2^1023).trans_le big
  have base := mul_le_mul big size (by positivity : (0:ℝ)≤1/2^676) kp.le
  have root : 1/(2:ℝ)^338≤Real.sqrt (high-low) :=
    (Real.le_sqrt (by positivity) dp.le).mpr ((by norm_num :
      (1/(2:ℝ)^338)^2=1/2^676).trans_le size)
  have scale := mul_le_mul base root (by positivity : (0:ℝ)≤1/2^338) (mul_nonneg kp.le dp.le)
  have room := (by norm_num : (72:ℝ)≤2^1023*(1/2^676)).trans base
  have ray := rounded kp one (sub_pos.mp dp) two center room weights
  have exact' : (2:ℝ)^1023*(1/2^676)*(1/2^338)=512 := by norm_num
  rw [exact'] at scale
  have above : (3:ℝ)<(upperTrace K low high a b:ℝ)-(lowerTrace K low high a b:ℝ) := by
    linarith only [scale,ray]
  exact_mod_cast above

end PrimeFactors.QuotientStripPellWidth
