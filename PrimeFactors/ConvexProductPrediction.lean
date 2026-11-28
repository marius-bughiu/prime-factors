import PrimeFactors.VariationProductPrediction
import Mathlib.Analysis.Convex.Deriv

/-!
# How often can a convex or concave function of pq approximate ap+bq?

A differentiable convex function has a monotone derivative. For a concave
function the monotonicity is reversed. Where the derivative lies between
zero and 4b/U its total variation is at most 4b/U, so a common affine
family covers the corresponding integer positions. In each of the two
remaining regions, changing q at fixed p changes the prediction error by
at least b per unit. Combining the three counts gives the unconditional
bound on the full eligible population, for any magnitude of derivative.
-/

namespace PrimeFactors.ConvexProductPrediction
open Finset CurvedProductPrediction
open MixedPrefixSample (eligible primes sample mem_ordered)
open scoped Classical
open private PrimeFactors.CurvedProductPrediction.eligible_product from PrimeFactors.CurvedProductPrediction
open private PrimeFactors.card_le_real_diameter from PrimeFactors.WeightedBands
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible primes sample MixedPrefixSample.ordered hits AffineProductCoverage.menu
  AffineProductCoverage.fitted

noncomputable abbrev prodR (z : ℕ×ℕ) : ℝ := (z.1:ℝ)*z.2
noncomputable abbrev cut (b : ℕ) : ℝ := 4*b/(U:ℝ)

/-- All integer sampling positions are public. Their selection requires only F and g. -/
noncomputable def positions (g : ℝ→ℝ) (b : ℕ) : Finset ℝ :=
  ((range (U^2+1)).image (fun n : ℕ => (n:ℝ))).filter fun n =>
    n∈domain ∧ 0≤g n ∧ g n≤cut b

private theorem pos_mem (g : ℝ→ℝ) (b : ℕ) {z : ℕ×ℕ} (el : z∈eligible)
    (lo : 0≤g (prodR z)) (hi : g (prodR z)≤cut b) : prodR z∈positions g b := by
  have dom := PrimeFactors.CurvedProductPrediction.eligible_product el
  have hiN : z.1*z.2≤U^2 := by exact_mod_cast dom.2
  refine mem_filter.mpr ⟨mem_image.mpr ⟨z.1*z.2,mem_range.mpr (by omega),?_⟩,dom,lo,hi⟩
  simp only [Nat.cast_mul,prodR]

/-- All middle-derivative positions share this finite collection of public lines. -/
theorem middle_cover (F g : ℝ→ℝ) (b : ℕ)
    (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (shape : MonotoneOn g domain ∨ AntitoneOn g domain) :
    ∃ α β : ℕ→ℝ,∀ n∈positions g b,∃ i∈range ((b+2)*2^510), |F n-(α i*n+β i)|≤1 := by
  let P := positions g b
  rcases P.eq_empty_or_nonempty with em|ne
  · exact ⟨fun _ =>0,fun _ =>0,by change ∀ n∈P,_; simp [em]⟩
  let l := P.min' ne
  let h := P.max' ne
  have lm := (mem_filter.mp (show l∈positions g b from min'_mem P ne)).2
  have hm := (mem_filter.mp (show h∈positions g b from max'_mem P ne)).2
  have lr : l≤h := min'_le _ _ (max'_mem _ _)
  let I := Set.Icc l h
  have sub : I⊆domain := Set.Icc_subset_Icc lm.1.1 hm.1.2
  have d (x : ℝ) (xm : x∈I) := (dg x (sub xm)).mono sub
  have mp : 0<(b+2)*2^510 := by positivity
  let H : ℝ := 2^1534
  have hp : 0<H := by dsimp [H]; positivity
  have span : h-l≤(2:ℝ)^2047 := by
    apply (sub_le_sub hm.1.2 lm.1.1).trans
    norm_num [U,lower]
  have room (v : ℝ) (bound : v≤cut b) :
      (h-l)/H+H*v≤(((b+2)*2^510:ℕ):ℝ)*4 := by
    have l1 := div_le_div_of_nonneg_right span hp.le
    have l2 := mul_le_mul_of_nonneg_left bound hp.le
    apply (add_le_add l1 l2).trans
    dsimp [H,U,cut]
    push_cast
    ring_nf
    norm_num
  have members (x : ℝ) (xm : x∈P) : x∈I := ⟨min'_le _ _ xm,le_max' _ _ xm⟩
  rcases shape with mono|anti
  · apply VariationProductPrediction.controlled_cover P lr hp mp members d (V:=g)
    · intro x xm y ym xy
      rw [abs_of_nonneg (sub_nonneg.mpr (mono (sub xm) (sub ym) xy))]
    · exact room _ (by linarith only [hm.2.2,lm.2.1])
  · apply VariationProductPrediction.controlled_cover P lr hp mp members d (V:=fun x => -g x)
    · intro x xm y ym xy
      rw [abs_of_nonpos (sub_nonpos.mpr (anti (sub xm) (sub ym) xy))]
      linarith
    · exact room _ (by linarith only [lm.2.2,hm.2.1])

/-- A direct full-width finite count on one of the two extreme derivative intervals. -/
private theorem tail_count (S : Finset (ℕ×ℕ)) (u R : ℕ)
    (box : ∀ z∈S,z.1<u ∧ z.2<u)
    (diam : ∀ p q r : ℕ,(p,q)∈S → (p,r)∈S → q≤r → (r:ℝ)-q≤2*R) :
    S.card≤u*(2*R+1) := by
  let rows (p : ℕ) := (range u).filter fun q => (p,q)∈S
  have rcap (p : ℕ) : (rows p).card≤2*R+1 := by
    exact_mod_cast PrimeFactors.card_le_real_diameter (rows p) (show 0≤2*(R:ℝ) by positivity)
      (fun q qm r rm qr => diam p q r (mem_filter.mp qm).2 (mem_filter.mp rm).2 qr)
  calc _ ≤ ((range u).sigma rows).card := by
           apply card_le_card_of_injOn (fun z : ℕ×ℕ => (⟨z.1,z.2⟩ : (_ : ℕ) × ℕ))
           · intro z zm
             exact mem_sigma.mpr ⟨mem_range.mpr (box z zm).1,mem_filter.mpr ⟨mem_range.mpr (box z zm).2,zm⟩⟩
           · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ eq
             exact Prod.ext (congrArg Sigma.fst eq) (congrArg (fun z : (_ : ℕ) × ℕ => z.2) eq)
       _ = ∑ p∈range u,(rows p).card := card_sigma ..
       _ ≤ ∑ _p∈range u,(2*R+1) := sum_le_sum (fun p _ => rcap p)
       _ = _ := by simp

private theorem wbox {z : ℕ×ℕ} (el : z∈eligible) :
    U/2≤z.1 ∧ z.1<U ∧ z.2<U := by
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  exact ⟨pm.1.1,pm.1.2,qm.1.2⟩

noncomputable def tail (F g : ℝ→ℝ) (a b R : ℕ) (high : Bool) := (hits F a b R).filter
  fun z => if high then cut b≤g (prodR z) else g (prodR z)≤0

/-- On each exterior interval the error varies by at least b per unit change
of q. Convexity sandwiches the secant slope between the endpoint derivatives;
concavity reverses the endpoint order, with the same interval for slopes. -/
theorem extreme (F : ℝ→ℝ) (df : DifferentiableOn ℝ F domain)
    (shape : ConvexOn ℝ domain F ∨ ConcaveOn ℝ domain F) (a b R : ℕ) (bp : 0<b) (high : Bool) :
    (tail F (derivWithin F domain) a b R high).card≤U*(2*R+1) := by
  let g := derivWithin F domain
  apply tail_count
  · intro z zm
    rw [tail,mem_filter,hits,mem_filter] at zm
    exact (wbox zm.1.1).2
  intro p q r qm rm qr
  rcases qr.eq_or_lt with same|strict
  · subst r; simp
  rw [tail,mem_filter,hits,mem_filter] at qm rm
  have qe := qm.1
  have re := rm.1
  have qd : (p:ℝ)*q∈domain := PrimeFactors.CurvedProductPrediction.eligible_product qe.1
  have rd : (p:ℝ)*r∈domain := PrimeFactors.CurvedProductPrediction.eligible_product re.1
  have cp := (wbox qe.1).1
  have minP : (U:ℝ)/2≤p := (by norm_num [U] : (U:ℝ)/2=((U/2:ℕ):ℝ)).trans_le (by exact_mod_cast cp)
  have pp : (0:ℝ)<p := (by norm_num [U] : 0<(U:ℝ)/2).trans_le minP
  have delta : 0<(r:ℝ)-q := sub_pos.mpr (by exact_mod_cast strict)
  have pos : (p:ℝ)*q<p*r := mul_lt_mul_of_pos_left (by exact_mod_cast strict) pp
  let m := slope F ((p:ℝ)*q) ((p:ℝ)*r)
  have sec : (g ((p:ℝ)*q)≤m ∧ m≤g ((p:ℝ)*r)) ∨ (g ((p:ℝ)*r)≤m ∧ m≤g ((p:ℝ)*q)) := by
    rcases shape with cv|cc
    · exact Or.inl ⟨cv.derivWithin_le_slope qd rd pos (df _ qd),cv.slope_le_derivWithin qd rd pos (df _ rd)⟩
    · exact Or.inr ⟨cc.derivWithin_le_slope qd rd pos (df _ rd),cc.slope_le_derivWithin qd rd pos (df _ qd)⟩
  have form : F ((p:ℝ)*r)-F ((p:ℝ)*q)=m*(p*((r:ℝ)-q)) := by
    have s := (eq_div_iff (sub_pos.mpr pos).ne').mp (slope_def_field F ((p:ℝ)*q) ((p:ℝ)*r))
    exact s.symm.trans (by ring)
  have qfit := abs_le.mp qe.2
  have rfit := abs_le.mp re.2
  change -(R:ℝ)≤a*(p:ℝ)+b*q-F ((p:ℝ)*q) ∧ a*(p:ℝ)+b*q-F ((p:ℝ)*q)≤R at qfit
  change -(R:ℝ)≤a*(p:ℝ)+b*r-F ((p:ℝ)*r) ∧ a*(p:ℝ)+b*r-F ((p:ℝ)*r)≤R at rfit
  have bn : (1:ℝ)≤b := by exact_mod_cast bp
  have bg := mul_le_mul_of_nonneg_right bn delta.le
  cases high
  · have zq : g ((p:ℝ)*q)≤0 := qm.2
    have zr : g ((p:ℝ)*r)≤0 := rm.2
    have non : m≤0 := sec.elim (fun h => h.2.trans zr) (fun h => h.2.trans zq)
    have f := mul_nonpos_of_nonpos_of_nonneg non (mul_nonneg pp.le delta.le)
    nlinarith only [form,f,rfit.2,qfit.1,bg]
  · have zq : cut b≤g ((p:ℝ)*q) := qm.2
    have zr : cut b≤g ((p:ℝ)*r) := rm.2
    have lo : cut b≤m := sec.elim (fun h => zq.trans h.1) (fun h => zr.trans h.1)
    have ck : 0≤cut b := by dsimp [cut,U]; positivity
    have mp := mul_le_mul lo minP (by positivity) (le_trans ck lo)
    have id : (cut b)*((U:ℝ)/2)=2*b := by dsimp only [cut]; field_simp; ring
    rw [id] at mp
    have ll := mul_le_mul_of_nonneg_right mp delta.le
    nlinarith only [form,ll,qfit.2,rfit.1,bg]

/-- No bound at all on total variation, on endpoint slopes, or on interval
curvature. Only the convex/concave direction of slope change is prescribed. -/
theorem population (F : ℝ→ℝ) (df : DifferentiableOn ℝ F domain)
    (shape : ConvexOn ℝ domain F ∨ ConcaveOn ℝ domain F) (a b R : ℕ) (bp : 0<b) :
    (hits F a b R).card ≤ (b+2)*2^510*((2+5688*(R+1))*U)+2*(U*(2*R+1)) := by
  let g := derivWithin F domain
  have dg (x : ℝ) (xm : x∈domain) := (df x xm).hasDerivWithinAt
  have ord : MonotoneOn g domain ∨ AntitoneOn g domain :=
    shape.elim (fun cv => Or.inl (cv.monotoneOn_derivWithin df)) (fun cc => Or.inr (cc.antitoneOn_derivWithin df))
  obtain ⟨α,β,lines⟩ := middle_cover F g b dg ord
  let mid := AffineProductCoverage.menu (range ((b+2)*2^510)) a b α β (R+1)
  let lo := tail F g a b R false
  let hi := tail F g a b R true
  have sub : hits F a b R⊆mid∪lo∪hi := by
    intro z zm
    have fit := zm
    rw [hits,mem_filter] at fit
    by_cases n : g (prodR z)≤0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨zm,n⟩))
    by_cases up : cut b≤g (prodR z)
    · exact mem_union_right _ (mem_filter.mpr ⟨zm,up⟩)
    obtain ⟨i,im,close⟩ := lines (prodR z) (pos_mem g b fit.1 (le_of_not_ge n) (le_of_not_ge up))
    apply mem_union_left _ (mem_union_left _ ?_)
    dsimp only [mid]
    rw [AffineProductCoverage.menu,mem_biUnion]
    refine ⟨i,im,?_⟩
    rw [AffineProductCoverage.fitted,mem_filter]
    refine ⟨fit.1,?_⟩
    have sum := (abs_sub_le ((a:ℝ)*z.1+b*z.2) (F (prodR z))
      (α i*prodR z+β i)).trans (add_le_add fit.2 close)
    simpa only [Nat.cast_add_one] using sum
  have mb := AffineProductCoverage.menu_bound (range ((b+2)*2^510)) a b bp α β (R+1)
  rw [card_range] at mb
  have lb := extreme F df shape a b R bp false
  have hb := extreme F df shape a b R bp true
  have cost := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le mid lo) _))
  exact cost.trans ((Nat.add_le_add (Nat.add_le_add mb lb) hb).trans_eq (by ring))

theorem ordinary (F : ℝ→ℝ) (df : DifferentiableOn ℝ F domain)
    (shape : ConvexOn ℝ domain F ∨ ConcaveOn ℝ domain F) :
    2^472*(hits F 1 1 1).card<eligible.card :=
  AffineProductCoverage.all_pairs_fraction (population F df shape 1 1 1 (by decide)) (by decide +kernel)

end PrimeFactors.ConvexProductPrediction
