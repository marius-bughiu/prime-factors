import PrimeFactors.ConvexProductConsequences

/-!
# Predictors assembled from finitely many convex or concave arcs

Extend each closed arc by its endpoint tangent lines, preserving the local
values and the direction of slope change. A finite cover of the full product
interval can then use the global family count. Each arc needs its own
within-interval derivative, so adjacent arcs may meet at a corner. To come
within one of half the eligible ordinary factor sums requires more than
2^471 arcs.
-/

namespace PrimeFactors.ConvexProductArcs
open Set
open scoped Classical

/-- Extend a differentiable convex or concave function from an arbitrary
closed interval by its two endpoint tangents. The result has the same shape
on all of ℝ, including in the degenerate one-point case. -/
theorem extension {l h : ℝ} (lh : l≤h) (F : ℝ→ℝ) (df : DifferentiableOn ℝ F (Icc l h))
    (shape : ConvexOn ℝ (Icc l h) F ∨ ConcaveOn ℝ (Icc l h) F) :
    ∃ G : ℝ→ℝ, EqOn G F (Icc l h) ∧ Differentiable ℝ G ∧
      (ConvexOn ℝ univ G ∨ ConcaveOn ℝ univ G) := by
  let I := Icc l h
  let g := derivWithin F I
  let c (x : ℝ) := min h (max l x)
  let tangent (a x : ℝ) := F a+g a*(x-a)
  let G (x : ℝ) := if x<l then tangent l x else if h<x then tangent h x else F x
  have left (x : ℝ) (hx : x≤l) : G x=tangent l x := by
    rcases hx.eq_or_lt with rfl|lt
    · simp [G,tangent,not_lt.mpr lh]
    · simp [G,lt]
  have right (x : ℝ) (hx : h≤x) : G x=tangent h x := by
    rcases hx.eq_or_lt with rfl|lt
    · simp [G,tangent,not_lt.mpr lh]
    · simp [G,lt,not_lt.mpr (lh.trans lt.le)]
  have middle : EqOn G F I := fun x hx => by
    simp [G,not_lt.mpr hx.1,not_lt.mpr hx.2]
  have center (x : ℝ) (hx : x∈I) : c x=x := by simp [c,max_eq_right hx.1,min_eq_right hx.2]
  have tder (a x : ℝ) : HasDerivAt (tangent a) (g a) x := by
    simpa only [tangent,mul_one] using (((hasDerivAt_id x).sub_const a).const_mul (g a)).const_add (F a)
  have onClosed (s : Set ℝ) (cl : IsClosed s) (x : ℝ)
      (inS : x∈s → HasDerivWithinAt G (g (c x)) s x) : HasDerivWithinAt G (g (c x)) s x := by
    by_cases xm : x∈s
    · exact inS xm
    · apply HasFDerivWithinAt.of_not_mem_closure
      rwa [cl.closure_eq]
  have gd (x : ℝ) : HasDerivAt G (g (c x)) x := by
    have under := onClosed (Iic l) isClosed_Iic x (by
      intro xm
      change x≤l at xm
      have eq : c x=l := by simp [c,max_eq_left xm,min_eq_right lh]
      rw [eq]
      exact (tder l x).hasDerivWithinAt.congr_of_mem (fun y ym => left y ym) xm)
    have inner := onClosed I isClosed_Icc x (by
      intro xm
      rw [center x xm]
      exact (df x xm).hasDerivWithinAt.congr_of_mem middle xm)
    have over := onClosed (Ici h) isClosed_Ici x (by
      intro xm
      change h≤x at xm
      have eq : c x=h := by simp [c,max_eq_right (lh.trans xm),min_eq_left xm]
      rw [eq]
      exact (tder h x).hasDerivWithinAt.congr_of_mem (fun y ym => right y ym) xm)
    have all := (under.union inner).union over
    change HasDerivWithinAt G (g (c x)) ((Iic l∪Icc l h)∪Ici h) x at all
    rwa [Iic_union_Icc_eq_Iic lh,Iic_union_Ici,hasDerivWithinAt_univ] at all
  have dG : Differentiable ℝ G := fun x => (gd x).differentiableAt
  have mem (x : ℝ) : c x∈I := ⟨le_min lh (le_max_left _ _),min_le_left _ _⟩
  have mono : Monotone c := fun _ _ xy => min_le_min_left _ (max_le_max_left _ xy)
  refine ⟨G,middle,dG,?_⟩
  rcases shape with cv|cc
  · apply Or.inl
    apply MonotoneOn.convexOn_of_deriv convex_univ dG.continuous.continuousOn dG.differentiableOn
    intro x _ y _ xy
    rw [(gd x).deriv,(gd y).deriv]
    exact cv.monotoneOn_derivWithin df (mem x) (mem y) (mono xy)
  · apply Or.inr
    apply AntitoneOn.concaveOn_of_deriv convex_univ dG.continuous.continuousOn dG.differentiableOn
    intro x _ y _ xy
    rw [(gd x).deriv,(gd y).deriv]
    exact cc.antitoneOn_derivWithin df (mem x) (mem y) (mono xy)

open Finset CurvedProductPrediction
open MixedPrefixSample (eligible)
open private PrimeFactors.CurvedProductPrediction.eligible_product from PrimeFactors.CurvedProductPrediction
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192
attribute [local irreducible] hits eligible

/-- Charge every arc of a finite closed cover, including overlapping arcs. -/
theorem population {ι : Type*} (I : Finset ι) (lo hi : ι→ℝ) (F : ℝ→ℝ)
    (order : ∀ i∈I,lo i≤hi i) (df : ∀ i∈I,DifferentiableOn ℝ F (Icc (lo i) (hi i)))
    (shape : ∀ i∈I,ConvexOn ℝ (Icc (lo i) (hi i)) F ∨ ConcaveOn ℝ (Icc (lo i) (hi i)) F)
    (cover : ∀ x∈domain,∃ i∈I,x∈Icc (lo i) (hi i)) (a b R : ℕ) (bp : 0<b) :
    (hits F a b R).card≤I.card*((b+2)*2^510*((2+5688*(R+1))*U)+2*(U*(2*R+1))) := by
  choose G cert using fun i : {j // j∈I} => extension (order i i.2) F (df i i.2) (shape i i.2)
  have inside : hits F a b R⊆I.attach.biUnion (fun i => hits (G i) a b R) := by
    intro z zm
    rw [hits,mem_filter] at zm
    obtain ⟨j,jm,localMem⟩ := cover _ (PrimeFactors.CurvedProductPrediction.eligible_product zm.1)
    let i : {j // j∈I} := ⟨j,jm⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i,mem_attach _ _,?_⟩
    rw [hits,mem_filter]
    exact ⟨zm.1,by rw [(cert i).1 localMem]; exact zm.2⟩
  have fam := ConvexProductPrediction.family I.attach G
    (fun i _ => (cert i).2.1.differentiableOn)
    (fun i _ => (cert i).2.2.imp
      (fun cv => cv.subset (subset_univ _) (convex_Icc ..))
      (fun cc => cc.subset (subset_univ _) (convex_Icc ..))) a b R bp
  simpa only [card_attach] using (card_le_card inside).trans fam

/-- The bound uses all eligible pairs as the denominator, at unit error. -/
theorem half_requires_many {ι : Type*} (I : Finset ι) (lo hi : ι→ℝ) (F : ℝ→ℝ)
    (order : ∀ i∈I,lo i≤hi i) (df : ∀ i∈I,DifferentiableOn ℝ F (Icc (lo i) (hi i)))
    (shape : ∀ i∈I,ConvexOn ℝ (Icc (lo i) (hi i)) F ∨ ConcaveOn ℝ (Icc (lo i) (hi i)) F)
    (cover : ∀ x∈domain,∃ i∈I,x∈Icc (lo i) (hi i))
    (share : eligible.card≤2*(hits F 1 1 1).card) : 2^471<I.card := by
  by_contra! small
  have bound := (population I lo hi F order df shape cover 1 1 1 (by decide)).trans (Nat.mul_le_mul_right _ small)
  exact (not_le.mpr (AffineProductCoverage.all_pairs_fraction (k:=1) bound (by decide +kernel))) share

end PrimeFactors.ConvexProductArcs
