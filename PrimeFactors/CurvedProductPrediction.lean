import PrimeFactors.AffineProductCoverage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Approximating smooth predictions by a finite family of affine functions

Across the full 2,048-bit product interval, split the product axis into
2^511 closed intervals of width 2^1536. If the derivative changes by at
most 4/U³ per unit for U = 2^1024, the tangent at the midpoint of each
interval has error at most one there. One-sided derivatives at the ends
of the full interval suffice. Both coefficients of every line are fixed
by the function and the public grid. Each further bisection permits four
times the derivative variation and doubles the number of affine functions.
-/

namespace PrimeFactors.CurvedProductPrediction

open Finset
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

abbrev U : ℕ := 2^1024
abbrev pieces : ℕ := 2^511
noncomputable abbrev width : ℝ := 2^1536
noncomputable abbrev lower : ℝ := (U:ℝ)^2/2
def domain : Set ℝ := Set.Icc lower ((U:ℝ)^2)
noncomputable def left (i : ℕ) : ℝ := lower+i*width
noncomputable def center (i : ℕ) : ℝ := left i+width/2

abbrev refinedPieces (t : ℕ) := 2^(511+t)
noncomputable def refinedWidth (t : ℕ) := width/(2:ℝ)^t
noncomputable def refinedCenter (t i : ℕ) := lower+i*refinedWidth t+refinedWidth t/2
noncomputable def curvature (t : ℕ) := 4*(2:ℝ)^(2*t)/(U:ℝ)^3

/-- For the stated refinements, the distance from midpoint to endpoint is
the dyadic power 2^(1535−t). -/
theorem half_width {t : ℕ} (ht : t≤1535) : refinedWidth t/2=(2:ℝ)^(1535-t) := by
  have index : (1535-t)+t=1535 := by omega
  unfold refinedWidth
  field_simp
  rw [←mul_assoc,show (2:ℝ)^(1535-t)*2^t=(2:ℝ)^1535 by rw [←pow_add,index]]
  norm_num [width]

private theorem grid_end (t : ℕ) : lower+(refinedPieces t:ℝ)*refinedWidth t=(U:ℝ)^2 := by
  simp only [refinedPieces,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,refinedWidth]
  field_simp
  ring_nf

private theorem unit_error (t : ℕ) : curvature t*(refinedWidth t/2)^2≤1 := by
  calc
    _ = width^2/(U:ℝ)^3 := by
      simp only [curvature,two_mul,pow_add,refinedWidth]
      field_simp
      ring
    _ ≤ 1 := by norm_num [U,width]

private theorem grid {A w x : ℝ} {M : ℕ} (wp : 0<w) (mp : 0<M)
    (low : A≤x) (high : x≤A+M*w) :
    ∃ i<M, A+i*w≤x ∧ x≤A+i*w+w := by
  let t := (x-A)/w
  have pos : 0≤t := div_nonneg (sub_nonneg.mpr low) wp.le
  have equal : x=A+t*w := by dsimp only [t]; field_simp
  rcases high.eq_or_lt with top|lt
  · refine ⟨M-1,by omega,?_⟩
    have n : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤M),Nat.cast_one]
    rw [top,n]
    constructor <;> nlinarith
  · have less : t<M := (div_lt_iff₀ wp).mpr (by linarith)
    refine ⟨⌊t⌋₊,(Nat.floor_lt pos).mpr less,?_⟩
    have a := mul_le_mul_of_nonneg_right (Nat.floor_le pos) wp.le
    have b := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) wp
    constructor <;> nlinarith only [equal,a,b]

/-- A midpoint tangent on one closed interval. The proof uses the mean
value inequality on the difference from that tangent. -/
theorem midpoint {F g : ℝ→ℝ} {s : Set ℝ} {l w L : ℝ} (wp : 0<w) (lp : 0≤L)
    (inside : Set.Icc l (l+w)⊆s)
    (dg : ∀ x∈s,HasDerivWithinAt F (g x) s x)
    (reg : ∀ x∈s,∀ y∈s, |g x-g y|≤L*|x-y|)
    {x : ℝ} (hx : x∈Set.Icc l (l+w)) :
    let c := l+w/2
    |F x-(g c*x+(F c-g c*c))|≤L*(w/2)^2 := by
  dsimp only
  let I := Set.Icc l (l+w)
  let c := l+w/2
  have hc : c∈I := ⟨by dsimp only [c]; linarith,by dsimp only [c]; linarith⟩
  have dist (y : ℝ) (hy : y∈I) : |y-c|≤w/2 :=
    abs_le.mpr ⟨by dsimp only [c]; linarith only [hy.1],by dsimp only [c]; linarith only [hy.2]⟩
  let H (y : ℝ) := F y-g c*y
  have dH (y : ℝ) (hy : y∈I) : HasDerivWithinAt H (g y-g c) I y := by
    have linear := (hasDerivWithinAt_id y I).const_mul (g c)
    simpa only [H,id_eq,mul_one] using ((dg y (inside hy)).mono inside).sub linear
  have bd (y : ℝ) (hy : y∈I) : ‖g y-g c‖≤L*(w/2) :=
    (reg y (inside hy) c (inside hc)).trans (mul_le_mul_of_nonneg_left (dist y hy) lp)
  have mean := (convex_Icc l (l+w)).norm_image_sub_le_of_norm_hasDerivWithin_le dH bd hc hx
  simp only [Real.norm_eq_abs,H] at mean
  calc
    _ = |(F x-g c*x)-(F c-g c*c)| := by dsimp only [c]; ring_nf
    _ ≤ _ := mean
    _ ≤ L*(w/2)^2 := by
      rw [pow_two,←mul_assoc]
      exact mul_le_mul_of_nonneg_left (dist x hx) (mul_nonneg lp (by positivity))

/-- Each of t bisections doubles the number of common tangents and
quadruples the allowed Lipschitz constant on the derivative. -/
theorem refined_cover (t : ℕ) (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤curvature t*|x-y|)
    {x : ℝ} (hx : x∈domain) :
    ∃ i∈range (refinedPieces t), let c := refinedCenter t i
      |F x-(g c*x+(F c-g c*c))|≤1 := by
  have wp : 0<refinedWidth t := by unfold refinedWidth width; positivity
  obtain ⟨i,im,l,r⟩ := grid wp (by unfold refinedPieces; positivity : 0<refinedPieces t)
    hx.1 (grid_end t ▸ hx.2)
  have last : (i:ℝ)+1≤refinedPieces t := by exact_mod_cast im
  let start := lower+i*refinedWidth t
  have sub : Set.Icc start (start+refinedWidth t)⊆domain := by
    intro y hy
    obtain ⟨yl,yr⟩ := hy
    have nw := mul_le_mul_of_nonneg_right last wp.le
    constructor
    · exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) wp.le)) yl
    · rw [←grid_end t]
      dsimp only [start] at yr
      linarith only [yr,nw,show ((i:ℝ)+1)*refinedWidth t=i*refinedWidth t+refinedWidth t by ring]
  have bound := midpoint wp (by unfold curvature U; positivity : 0≤curvature t) sub dg reg ⟨l,r⟩
  exact ⟨i,mem_range.mpr im,bound.trans (unit_error t)⟩

private theorem base_center (i : ℕ) : refinedCenter 0 i = center i := by
  simp [refinedCenter,refinedWidth,center,left]

private theorem base_curvature : curvature 0=4/(U:ℝ)^3 := by simp [curvature]

/-- 2^511 public lines approximate the full function to within one. -/
theorem cover (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤(4/(U:ℝ)^3)*|x-y|)
    {x : ℝ} (hx : x∈domain) :
    ∃ i∈range pieces,
      |F x-(g (center i)*x+(F (center i)-g (center i)*center i))|≤1 := by
  simpa only [base_center] using refined_cover 0 F g dg (base_curvature ▸ reg) hx

theorem refined_radius (t : ℕ) (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤curvature t*|x-y|)
    {x z R : ℝ} (hx : x∈domain) (fit : |z-F x|≤R) :
    ∃ i∈range (refinedPieces t), let c := refinedCenter t i
      |z-(g c*x+(F c-g c*c))|≤R+1 := by
  obtain ⟨i,im,close⟩ := refined_cover t F g dg reg hx
  exact ⟨i,im,(abs_sub_le ..).trans (add_le_add fit close)⟩

/-- Adding the tangent approximation to an arbitrary prediction tolerance. -/
theorem with_radius (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤(4/(U:ℝ)^3)*|x-y|)
    {x z R : ℝ} (hx : x∈domain) (fit : |z-F x|≤R) :
    ∃ i∈range pieces, |z-(g (center i)*x+(F (center i)-g (center i)*center i))|≤R+1 := by
  simpa only [base_center] using refined_radius 0 F g dg (base_curvature ▸ reg) hx fit

/-- The product-only function 2√x satisfies the derivative hypothesis. -/
theorem twice_sqrt_regular :
    (∀ x∈domain,HasDerivWithinAt (fun y => 2*Real.sqrt y) (1/Real.sqrt x) domain x) ∧
    (∀ x∈domain,∀ y∈domain,
      |1/Real.sqrt x-1/Real.sqrt y|≤(4/(U:ℝ)^3)*|x-y|) := by
  have up : (0:ℝ)<U := by norm_num [U]
  have pos {x : ℝ} (hx : x∈domain) : 0<x :=
    (by dsimp only [lower]; positivity : 0<lower).trans_le hx.1
  have lowerRoot {x : ℝ} (hx : x∈domain) : (U:ℝ)/2≤Real.sqrt x := by
    have low := hx.1
    change (U:ℝ)^2/2≤x at low
    nlinarith only [low,Real.sq_sqrt (pos hx).le,Real.sqrt_nonneg x,sq_nonneg ((U:ℝ)/2-Real.sqrt x),
      sq_nonneg (U:ℝ)]
  constructor
  · intro x hx
    have deriv := ((Real.hasDerivAt_sqrt (pos hx).ne').const_mul 2).hasDerivWithinAt (s:=domain)
    convert deriv using 1
    field_simp [(Real.sqrt_pos.mpr (pos hx)).ne']
  · intro x hx y hy
    let X := Real.sqrt x
    let Y := Real.sqrt y
    have xp : 0<X := Real.sqrt_pos.mpr (pos hx)
    have yp : 0<Y := Real.sqrt_pos.mpr (pos hy)
    have xs : X^2=x := Real.sq_sqrt (pos hx).le
    have ys : Y^2=y := Real.sq_sqrt (pos hy).le
    have id : (1/X-1/Y)*(X*Y*(X+Y))=y-x := by rw [←xs,←ys]; field_simp [xp.ne',yp.ne']; ring
    have mag := congrArg abs id
    rw [abs_mul,abs_of_pos (by positivity : 0<X*Y*(X+Y)),abs_sub_comm y x] at mag
    have small := mul_le_mul (lowerRoot hx) (lowerRoot hy) (by positivity) xp.le
    have sum : (U:ℝ)≤X+Y := by simpa only [add_halves] using add_le_add (lowerRoot hx) (lowerRoot hy)
    have den := mul_le_mul small sum up.le (mul_nonneg xp.le yp.le)
    have scale : (U:ℝ)^3/4≤X*Y*(X+Y) := by nlinarith only [den]
    change |1/X-1/Y|≤(4/(U:ℝ)^3)*|x-y|
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos up 3)).mpr
    have h := mul_le_mul_of_nonneg_left scale (abs_nonneg (1/X-1/Y))
    rw [mag] at h
    calc
      _ = (|1/X-1/Y| * ((U:ℝ)^3/4))*4 := by ring
      _ ≤ |x-y| * 4 := mul_le_mul_of_nonneg_right h (by norm_num)
      _ = _ := mul_comm ..

open MixedPrefixSample (eligible primes sample ordered mem_ordered X)
attribute [local irreducible] eligible sample ordered primes

private theorem eligible_product {z : ℕ×ℕ} (h : z∈eligible) : (z.1:ℝ)*z.2∈domain := by
  rw [eligible,sample,mem_filter] at h
  obtain ⟨pm,qm,_,bits,_⟩ := mem_ordered.mp h.1
  rw [primes,mem_filter,Finset.mem_Ico] at pm qm
  have ub : z.1*z.2≤U*U := Nat.mul_le_mul (pm.1.2.le.trans (by decide +kernel))
    (qm.1.2.le.trans (by decide +kernel))
  constructor
  · have minN : (2:ℝ)*(X:ℝ)^2≤(z.1:ℝ)*z.2 := by exact_mod_cast bits
    apply le_trans _ minN
    norm_num [lower,U,X]
  · exact_mod_cast ub.trans_eq (sq U).symm

/-- The finite set counts every eligible pair whose genuine weighted sum
agrees with the real predictor to within R units. -/
noncomputable def hits (F : ℝ→ℝ) (a b R : ℕ) := eligible.filter fun z =>
  |a*(z.1:ℝ)+b*z.2-F ((z.1:ℝ)*z.2)|≤R

attribute [local irreducible] hits AffineProductCoverage.menu AffineProductCoverage.fitted

/-- Count over all eligible ordered prime inputs using all common tangents.
The bound also applies when the product determines which tangent to use. -/
theorem refined_population (t : ℕ) (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤curvature t*|x-y|)
    (a b R : ℕ) (bp : 0<b) : (hits F a b R).card≤refinedPieces t*((2+5688*(R+1))*U) := by
  let slopes i := g (refinedCenter t i)
  let intercepts i := F (refinedCenter t i)-g (refinedCenter t i)*refinedCenter t i
  have sub : hits F a b R⊆AffineProductCoverage.menu (range (refinedPieces t)) a b slopes intercepts (R+1) := by
    intro z hz
    rw [hits,mem_filter] at hz
    have el : z∈eligible := hz.1
    have approximation := refined_radius t F g dg reg (x:=(z.1:ℝ)*z.2) (z:=a*(z.1:ℝ)+b*z.2) (R:=(R:ℝ)) (eligible_product el) hz.2
    obtain ⟨i,im,close⟩ := approximation
    rw [AffineProductCoverage.menu,Finset.mem_biUnion]
    refine ⟨i,im,?_⟩
    rw [AffineProductCoverage.fitted,mem_filter]
    exact ⟨el,by simpa only [Nat.cast_add_one] using close⟩
  have bound := AffineProductCoverage.menu_bound (range (refinedPieces t)) a b bp slopes intercepts (R+1)
  rw [card_range] at bound
  exact (card_le_card sub).trans bound

/-- The natural curvature scale uses 2^511 common tangents. -/
theorem population (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤(4/(U:ℝ)^3)*|x-y|)
    (a b R : ℕ) (bp : 0<b) : (hits F a b R).card≤pieces*((2+5688*(R+1))*U) :=
  refined_population 0 F g dg (base_curvature ▸ reg) a b R bp

/-- Count all four proper allocations of 6pq with one scalar predictor. -/
noncomputable def properHits (F : ℝ→ℝ) (R : ℕ) := eligible.filter fun z =>
  ∃ x y : ℕ, x*y=6*(z.1*z.2) ∧ 1<(z.1*z.2).gcd x ∧ (z.1*z.2).gcd x<z.1*z.2 ∧
    |(x:ℝ)+y-F ((z.1:ℝ)*z.2)|≤R

attribute [local irreducible] properHits AffineProductCoverage.proper

theorem proper_population (t : ℕ) (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤curvature t*|x-y|)
    (R : ℕ) : (properHits F R).card≤4*(refinedPieces t*((2+5688*(R+1))*U)) := by
  let slopes i := g (refinedCenter t i)
  let intercepts i := F (refinedCenter t i)-g (refinedCenter t i)*refinedCenter t i
  have sub : properHits F R⊆AffineProductCoverage.proper (range (refinedPieces t)) slopes intercepts (R+1) := by
    intro z hz
    rw [properHits,mem_filter] at hz
    obtain ⟨el,x,y,prod,nt,pr,fit⟩ := hz
    obtain ⟨i,im,close⟩ := refined_radius t F g dg reg (x:=(z.1:ℝ)*z.2) (z:=(x:ℝ)+y) (R:=(R:ℝ))
      (eligible_product el) fit
    rw [AffineProductCoverage.proper,mem_filter]
    exact ⟨el,i,im,x,y,prod,nt,pr,by simpa only [Nat.cast_add_one] using close⟩
  have bound := AffineProductCoverage.proper_bound (range (refinedPieces t)) slopes intercepts (R+1)
  rw [card_range] at bound
  exact (card_le_card sub).trans bound

/-- A derivative Lipschitz constant 2^900 times the natural allowance
still gives strict unit-tolerance limits for a fixed sum and every proper split. -/
theorem curvature_fractions {t : ℕ} (ht : t≤471) (F g : ℝ→ℝ)
    (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤curvature t*|x-y|)
    (a b : ℕ) (bp : 0<b) :
    2^(473-t)*(hits F a b 1).card<eligible.card ∧
    2^(471-t)*(properHits F 1).card<eligible.card := by
  have fixed : 2^(473-t)*refinedPieces t=(2:ℕ)^984 := by
    rw [refinedPieces,←pow_add]; congr 1; omega
  have proper : 2^(471-t)*refinedPieces t=(2:ℕ)^982 := by
    rw [refinedPieces,←pow_add]; congr 1; omega
  constructor
  · apply AffineProductCoverage.all_pairs_fraction (refined_population t F g dg reg a b 1 bp)
    rw [←Nat.mul_assoc (2^(473-t)),fixed]
    decide +kernel
  · apply AffineProductCoverage.all_pairs_fraction (proper_population t F g dg reg 1)
    rw [Nat.mul_left_comm (2^(471-t)) 4,←Nat.mul_assoc (2^(471-t)),proper]
    decide +kernel

theorem high_curvature (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤(4*(2:ℝ)^900/(U:ℝ)^3)*|x-y|)
    (a b : ℕ) (bp : 0<b) :
    2^23*(hits F a b 1).card<eligible.card ∧ 2^21*(properHits F 1).card<eligible.card :=
  curvature_fractions (t:=450) (by decide) F g dg reg a b bp

/-- A predictor attaining either stated share must have a pair of
products on which its derivative changes faster than the displayed rate. -/
theorem necessary_variation (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (a b : ℕ) (bp : 0<b) (share : eligible.card≤2^23*(hits F a b 1).card ∨
      eligible.card≤2^21*(properHits F 1).card) :
    ∃ x∈domain, ∃ y∈domain, (4*(2:ℝ)^900/(U:ℝ)^3)*|x-y| < |g x-g y| := by
  by_contra! reg
  obtain ⟨fixed,proper⟩ := high_curvature F g dg reg a b bp
  exact share.elim (not_le.mpr fixed) (not_le.mpr proper)

/-- Unit tolerance for one smooth predictor and one fixed pair of weights. -/
theorem unit_fraction (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (reg : ∀ x∈domain,∀ y∈domain, |g x-g y|≤(4/(U:ℝ)^3)*|x-y|)
    (a b : ℕ) (bp : 0<b) : 2^473*(hits F a b 1).card<eligible.card :=
  AffineProductCoverage.all_pairs_fraction (population F g dg reg a b 1 bp) (by decide +kernel)

/-- Applying the same count to the explicit curved predictor 2√N. -/
theorem twice_sqrt_fraction (a b : ℕ) (bp : 0<b) :
    2^473*(hits (fun x => 2*Real.sqrt x) a b 1).card<eligible.card :=
  unit_fraction _ _ twice_sqrt_regular.1 twice_sqrt_regular.2 a b bp

end PrimeFactors.CurvedProductPrediction
