import PrimeFactors.FixedRatioSquareOccurrences

/-!
# A single possible square label near the upper product edge of a ratio band

Let U be the strict upper bound on the larger factor. A lower ratio bound l
implies lN < U². As N approaches U²/l, both factors lie in short intervals.
For the fixed 3:2 band, the eligible integer trace lies strictly above
2U + 3N/U and less than one unit away. This determines its value whenever
a square occurs on that row.
-/

namespace PrimeFactors.FixedRatioPublicEdge
open Finset QuotientStripFixedRationalPrimeBand MixedPrefixSample
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] eligible primes ordered sample

/-- Real feasibility and the coordinate rectangle follow from the ceiling on the
larger factor, the lower ratio bound, and the visible lower product cutoff. -/
theorem rectangle {p q U l e : ℝ} (pp : 0<p) (qu : q<U) (up : 0<U)
    (one : 1≤l) (en : 0≤e) (ratio : l*p≤q) (edge : U^2≤(l+e)*(p*q)) :
    U/(l+e)≤p ∧ p<U/l ∧ l*U/(l+e)≤q ∧ q<U ∧ q/p<l+e := by
  have lp : 0<l := by linarith
  have ep : 0<l+e := by linarith
  have qp : 0<q := (mul_pos lp pp).trans_le ratio
  have pl : U/(l+e)≤p := by
    apply (div_le_iff₀ ep).mpr
    apply (mul_le_mul_iff_of_pos_left up).mp
    nlinarith only [edge, mul_le_mul_of_nonneg_left qu.le (mul_nonneg ep.le pp.le)]
  have pu : p<U/l := (lt_div_iff₀ lp).mpr (by linarith only [ratio,qu])
  have ql : l*U/(l+e)≤q := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left pl lp.le).trans ratio
  refine ⟨pl,pu,ql,qu,(div_lt_iff₀ pp).mpr ?_⟩
  have low := (div_le_iff₀ ep).mp pl
  linarith only [qu,low]

/-- Exact deviation from the limiting trace at the upper factor endpoint.
The two roots of the trace equation are accounted for by the bound on the
actual ratio, whatever branch put a genuine sum into the row. -/
theorem limiting_trace {p q U l e a b : ℝ} (pp : 0<p) (qu : q<U) (up : 0<U)
    (one : 1≤l) (en : 0≤e) (ratio : l*p≤q) (edge : U^2≤(l+e)*(p*q))
    (bp : 0≤b) (increasing : b*(l+e)<a) :
    0<a*p+b*q-(b*U+a*(p*q)/U) ∧
    a*p+b*q-(b*U+a*(p*q)/U)≤U*e*(a-b*l) := by
  obtain ⟨pl,pu,ql,_,_⟩ := rectangle pp qu up one en ratio edge
  have lp : 0<l := by linarith
  have ep : 0<l+e := by linarith
  have ap : 0<a := (mul_nonneg bp ep.le).trans_lt increasing
  have pup : l*p<U := by linarith only [(lt_div_iff₀ lp).mp pu]
  have pdown : U≤p*(l+e) := (div_le_iff₀ ep).mp pl
  have pos : 0<a*p/U-b := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ up).mpr
    nlinarith only [mul_le_mul_of_nonneg_left pdown bp,mul_lt_mul_of_pos_right increasing pp]
  have factor : a*p/U-b≤a-b*l := by
    have pn : 0≤a-b*l := by nlinarith only [increasing,mul_nonneg bp en]
    calc a*p/U-b ≤ (a-b*l)/l := by
           apply (le_div_iff₀ lp).mpr
           have h : a*p*l/U≤a := (div_le_iff₀ up).mpr (by
             nlinarith only [mul_le_mul_of_nonneg_left pup.le ap.le])
           linarith only [show a*p/U*l=a*p*l/U by ring, h]
         _ ≤ a-b*l := (div_le_iff₀ lp).mpr (by
           nlinarith only [mul_nonneg pn (sub_nonneg.mpr one)])
  have gap : U-q≤U*e := by
    have h := (div_le_iff₀ ep).mp ql
    have wide : 1≤l+e := by linarith
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr qu.le) (sub_nonneg.mpr wide)]
  have id : a*p+b*q-(b*U+a*(p*q)/U)=(U-q)*(a*p/U-b) := by
    field_simp
    ring
  rw [id]
  exact ⟨mul_pos (sub_pos.mpr qu) pos, mul_le_mul gap factor pos.le (mul_nonneg up.le en)⟩

private theorem integer_above {n h k z : ℕ} (hp : 0<h)
    (lo : (k:ℝ)+(n:ℝ)/h<z) (hi : (z:ℝ)<k+(n:ℝ)/h+1) : z=k+n/h+1 := by
  let d := n/h
  have loN : d*h≤n := Nat.div_mul_le_self n h
  have hiN : n<(d+1)*h := by simpa only [Nat.mul_comm h] using Nat.lt_mul_div_succ n hp
  have pos : 0<(h:ℝ) := by exact_mod_cast hp
  have lov : (d:ℝ)≤(n:ℝ)/h := (le_div_iff₀ pos).mpr (by exact_mod_cast loN)
  have hiv : (n:ℝ)/h<d+1 := (div_lt_iff₀ pos).mpr (by exact_mod_cast hiN)
  have first : k+d<z := by exact_mod_cast (show (k:ℝ)+d<z by linarith)
  have last : z<k+d+2 := by exact_mod_cast (show (z:ℝ)<k+d+2 by linarith)
  dsimp only [d] at first last
  omega

abbrev U : ℕ := 2^1024
noncomputable abbrev lower : ℝ := 3/2-radius 15
noncomputable abbrev delta : ℝ := 1/2^524
/-- First integer strictly above the limiting trace at q = U. -/
def forcedLabel (N : ℕ) : ℕ := 2*U+3*N/U+1
/-- Product-only lower cutoff near the upper product edge of the band. -/
noncomputable def Edge (N : ℕ) : Prop := (U:ℝ)^2≤(lower+delta)*(N:ℝ)

/-- The strict geometric endpoint determines the sole possible integer trace. -/
theorem forced {p q : ℕ} (pp : 0<p) (qp : 0<q) (qu : q<U) (edge : Edge (p*q))
    (m : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15) :
    3*p+2*q=forcedLabel (p*q) := by
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have loc := (QuotientStripFixedRationalMirror.necessary pp qp m).1
  have h := limiting_trace (U:=(U:ℝ)) (e:=delta) (l:=lower) (a:=3) (b:=2) pr
    (by exact_mod_cast qu) (by norm_num [U]) (by norm_num [lower,radius])
    (by norm_num [delta]) ((le_div_iff₀ pr).mp loc)
    (by simpa only [Edge,Nat.cast_mul] using edge) (by norm_num)
    (by norm_num [lower,delta,radius])
  have width : (U:ℝ)*delta*(3-2*lower)<1 := by norm_num [U,lower,delta,radius]
  apply integer_above (by norm_num [U] : 0<U)
  · simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    linarith only [h.1]
  · simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact (sub_lt_iff_lt_add'.mp (h.2.trans_lt width))

/-- On an eligible prime input in this product slab, every successful square
on the fixed band has the same entirely public label. -/
theorem every_square {p q : ℕ} {z : ℤ} (el : (p,q)∈eligible) (edge : Edge (p*q))
    (m : z∈labels (p*q) 15) (sq : IsSquare (z^2-24*(p*q:ℕ))) :
    z=(forcedLabel (p*q):ℤ) := by
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,sz,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  have bal : q≤2*p := by omega
  have big : 25≤p*q := (by decide +kernel : 25≤2*X^2).trans sz
  obtain rfl := FixedRatioSquareOccurrences.unique_square pm.2 qm.2 el.2 bal big
    (by norm_num [radius]) (by norm_num [radius]) (by norm_num [radius]) m sq
  exact_mod_cast forced pm.2.pos qm.2.pos (by simpa only [X,U] using qm.1.2) edge m

end PrimeFactors.FixedRatioPublicEdge
