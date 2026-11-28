import PrimeFactors.CurvedProductPrediction
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Affine approximation from total variation of a derivative

On [A,B], let V be the accumulated variation of the derivative g. Group the
public sampling positions x by (x−A)/H + H(V(x)−V(A)), in intervals of width
four. For H>0 this gives M lines of unit error whenever (B−A)/H+H·TV≤4M.
On each group, the line uses the average of the derivatives at the two
endpoints and passes through F at their midpoint. All sampling positions
and the function may be fixed before any factor sums are available.
-/

namespace PrimeFactors.VariationProductPrediction
open Finset
open scoped Classical
open private PrimeFactors.CurvedProductPrediction.grid from PrimeFactors.CurvedProductPrediction
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

/-- A monotone controller is available for every derivative of bounded variation.
Its full increment is exactly mathlib's total variation. -/
theorem controller {A B : ℝ} (ab : A≤B) (g : ℝ→ℝ)
    (bv : BoundedVariationOn g (Set.Icc A B)) :
    ∃ V : ℝ→ℝ, V A=0 ∧ V B=(eVariationOn g (Set.Icc A B)).toReal ∧
      ∀ x∈Set.Icc A B,∀ y∈Set.Icc A B, x≤y → |g y-g x|≤V y-V x := by
  let s := Set.Icc A B
  let V := variationOnFromTo g s A
  have am : A∈s := ⟨le_rfl,ab⟩
  refine ⟨V,variationOnFromTo.self g s A,?_,?_⟩
  · change variationOnFromTo g (Set.Icc A B) A B=_
    rw [variationOnFromTo.eq_of_le _ _ ab,Set.inter_self]
  · intro x xm y ym xy
    have add := variationOnFromTo.add bv.locallyBoundedVariationOn am xm ym
    have sub := bv.mono (Set.inter_subset_left (t:=Set.Icc x y))
    have gap := sub.dist_le (show y∈s∩Set.Icc x y from ⟨ym,xy,le_rfl⟩)
      (show x∈s∩Set.Icc x y from ⟨xm,le_rfl,xy⟩)
    rw [Real.dist_eq,←variationOnFromTo.eq_of_le g s xy] at gap
    change |g y-g x|≤variationOnFromTo g s A y-variationOnFromTo g s A x
    linarith only [gap,add]

/-- Chosen slope uses both endpoint derivatives. This gives an extra
factor of two even if the derivative changes abruptly inside the interval. -/
theorem local_line {F g V : ℝ→ℝ} {s : Set ℝ} {l h : ℝ}
    (inside : Set.Icc l h ⊆ s)
    (dg : ∀ x∈s,HasDerivWithinAt F (g x) s x)
    (inc : ∀ x∈s,∀ y∈s,x≤y → |g y-g x|≤V y-V x)
    {x : ℝ} (hx : x∈Set.Icc l h) :
    let m := (g l+g h)/2
    let c := (l+h)/2
    |F x-(m*x+(F c-m*c))|≤(h-l)*(V h-V l)/4 := by
  let m := (g l+g h)/2
  let c := (l+h)/2
  have lr := hx.1.trans hx.2
  have lm := inside (Set.left_mem_Icc.mpr lr)
  have hm := inside (Set.right_mem_Icc.mpr lr)
  have vn : 0≤V h-V l := (abs_nonneg _).trans (inc l lm h hm lr)
  have cm : c∈Set.Icc l h := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  let H (z : ℝ) := F z-m*z
  have d (z : ℝ) (hz : z∈Set.Icc l h) : HasDerivWithinAt H (g z-m) (Set.Icc l h) z := by
    have w := (hasDerivWithinAt_id z (Set.Icc l h)).const_mul m
    simpa only [H,id_eq,mul_one] using ((dg z (inside hz)).mono inside).sub w
  have bd (y : ℝ) (ym : y∈Set.Icc l h) : ‖g y-m‖≤(V h-V l)/2 := by
    have a := abs_le.mp (inc l lm y (inside ym) ym.1)
    have b := abs_le.mp (inc y (inside ym) h hm ym.2)
    rw [Real.norm_eq_abs,abs_le]
    dsimp only [m]
    exact ⟨by linarith only [a.1,b.2],by linarith only [a.2,b.1]⟩
  have mv := (convex_Icc l h).norm_image_sub_le_of_norm_hasDerivWithin_le d bd cm hx
  simp only [Real.norm_eq_abs,H] at mv
  have dist : |x-c|≤(h-l)/2 := abs_le.mpr ⟨by dsimp [c]; linarith only [hx.1],
    by dsimp [c]; linarith only [hx.2]⟩
  calc
    _ = |(F x-m*x)-(F c-m*c)| := by dsimp [m,c]; ring_nf
    _ ≤ _ := mv
    _ ≤ ((V h-V l)/2)*((h-l)/2) := mul_le_mul_of_nonneg_left dist (by linarith only [vn])
    _ = _ := by ring

noncomputable def score (V : ℝ→ℝ) (A H x : ℝ) := (x-A)/H+H*(V x-V A)

private theorem product_of_level {V : ℝ→ℝ} {A H l h : ℝ} (hp : 0<H)
    (ord : l≤h) (vord : V l≤V h) (span : score V A H h-score V A H l≤4) :
    (h-l)*(V h-V l)/4≤1 := by
  let x := (h-l)/H
  let y := H*(V h-V l)
  have xn : 0≤x := div_nonneg (sub_nonneg.mpr ord) hp.le
  have yn : 0≤y := mul_nonneg hp.le (sub_nonneg.mpr vord)
  have xy : x+y≤4 := by
    have id : x+y=score V A H h-score V A H l := by dsimp [x,y,score]; ring
    exact id.trans_le span
  have sq := mul_self_le_mul_self (add_nonneg xn yn) xy
  have pq : x*y=(h-l)*(V h-V l) := by dsimp [x,y]; field_simp; ring
  nlinarith only [sq,sq_nonneg (x-y),pq]

/-- Estimates for a finite set of public sampling positions. They may be
all integer products in the entire domain. No factorization data select the lines. -/
theorem controlled_cover (P : Finset ℝ) {A B H : ℝ} {M : ℕ} {F g V : ℝ→ℝ}
    (ab : A≤B) (hp : 0<H) (mp : 0<M) (inP : ∀ x∈P,x∈Set.Icc A B)
    (dg : ∀ x∈Set.Icc A B,HasDerivWithinAt F (g x) (Set.Icc A B) x)
    (inc : ∀ x∈Set.Icc A B,∀ y∈Set.Icc A B,x≤y → |g y-g x|≤V y-V x)
    (cap : (B-A)/H+H*(V B-V A)≤(M:ℝ)*4) :
    ∃ a b : ℕ→ℝ,∀ x∈P,∃ i∈range M,|F x-(a i*x+b i)|≤1 := by
  let T := score V A H
  let group (i : ℕ) := P.filter fun x => (i:ℝ)*4≤T x ∧ T x ≤ (i:ℝ)*4+4
  have line (i : ℕ) : ∃ a b : ℝ,∀ x∈group i, |F x-(a*x+b)|≤1 := by
    rcases (group i).eq_empty_or_nonempty with em|ne
    · exact ⟨0,0,by simp [em]⟩
    let l := (group i).min' ne
    let h := (group i).max' ne
    have lm := mem_filter.mp (show l∈group i from min'_mem _ _)
    have hm := mem_filter.mp (show h∈group i from max'_mem _ _)
    have lo := inP l lm.1
    have hi := inP h hm.1
    have lr : l≤h := min'_le _ _ (max'_mem _ _)
    have orV : V l≤V h := by have v := inc l lo h hi lr; linarith only [v,abs_nonneg (g h-g l)]
    have diff : T h-T l≤4 := by linarith only [lm.2.1,hm.2.2]
    have budget := product_of_level hp lr orV diff
    let m := (g l+g h)/2
    let c := (l+h)/2
    refine ⟨m,F c-m*c,?_⟩
    intro x xm
    have bound := local_line (Set.Icc_subset_Icc lo.1 hi.2) dg inc
      (show x∈Set.Icc l h from ⟨min'_le _ _ xm,le_max' _ _ xm⟩)
    exact bound.trans budget
  choose a b lines using line
  refine ⟨a,b,?_⟩
  intro x xm
  have h := inP x xm
  have low : 0≤T x := by
    have w := inc A (Set.left_mem_Icc.mpr ab) x h h.1
    exact add_nonneg (div_nonneg (sub_nonneg.mpr h.1) hp.le) (mul_nonneg hp.le ((abs_nonneg _).trans w))
  have high : T x≤(M:ℝ)*4 := by
    have w := inc x h B (Set.right_mem_Icc.mpr ab) h.2
    have xx : V x≤V B := by linarith only [w,abs_nonneg (g B-g x)]
    have q := div_le_div_of_nonneg_right (sub_le_sub_right h.2 A) hp.le
    dsimp only [T,score]
    exact (add_le_add q (mul_le_mul_of_nonneg_left (sub_le_sub_right xx _) hp.le)).trans cap
  obtain ⟨i,im,l,r⟩ := PrimeFactors.CurvedProductPrediction.grid (by norm_num : (0:ℝ)<4) mp
    (A:=0) low (by simpa only [zero_add] using high)
  exact ⟨i,mem_range.mpr im,lines i x (mem_filter.mpr ⟨xm,by simpa only [zero_add] using l,
    by simpa only [zero_add] using r⟩)⟩

theorem finite_cover (P : Finset ℝ) {A B H : ℝ} {M : ℕ} {F g : ℝ→ℝ}
    (ab : A≤B) (hp : 0<H) (mp : 0<M) (inP : ∀ x∈P,x∈Set.Icc A B)
    (dg : ∀ x∈Set.Icc A B,HasDerivWithinAt F (g x) (Set.Icc A B) x)
    (bv : BoundedVariationOn g (Set.Icc A B))
    (cap : (B-A)/H+H*(eVariationOn g (Set.Icc A B)).toReal≤(M:ℝ)*4) :
    ∃ a b : ℕ→ℝ,∀ x∈P,∃ i∈range M,|F x-(a i*x+b i)|≤1 := by
  obtain ⟨V,va,vb,inc⟩ := controller ab g bv
  exact controlled_cover P ab hp mp inP dg inc (by rwa [va,sub_zero,vb])

end PrimeFactors.VariationProductPrediction
