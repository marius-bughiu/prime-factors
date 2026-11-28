import PrimeFactors.VariationProductPrediction

/-!
# Agreement with a smooth product predictor using only its total slope variation

For U=2^1024, sample every integer in the full product interval [U²/2,U²].
Bounding the total variation of F′ by 2·4^t/U gives an affine approximation
of error one with at most 2^(511+t) lines. A predicted sum within one
therefore lies within two of one of these lines. The fixed-sum and proper
multiplier-six fractions use the full eligible prime-pair population.
-/

namespace PrimeFactors.VariationProductPrediction
open Finset CurvedProductPrediction
open MixedPrefixSample (eligible)
open private PrimeFactors.CurvedProductPrediction.eligible_product from PrimeFactors.CurvedProductPrediction
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible hits properHits AffineProductCoverage.menu AffineProductCoverage.fitted
  AffineProductCoverage.proper

noncomputable def limit (t : ℕ) : ℝ := (2*((2:ℝ)^t)^2)/(U:ℝ)
noncomputable def positions : Finset ℝ :=
  ((range (U^2+1)).image (fun n : ℕ => (n:ℝ))).filter fun x => x∈domain

private theorem eligible_pos {z : ℕ×ℕ} (el : z∈eligible) : (z.1:ℝ)*z.2∈positions := by
  have dom := PrimeFactors.CurvedProductPrediction.eligible_product el
  have sn : z.1*z.2≤U^2 := by exact_mod_cast dom.2
  exact mem_filter.mpr ⟨mem_image.mpr ⟨z.1*z.2,mem_range.mpr (by omega),Nat.cast_mul ..⟩,dom⟩

theorem bounded_menu (t : ℕ) (F g : ℝ→ℝ) (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (bv : BoundedVariationOn g domain) (cap : (eVariationOn g domain).toReal≤limit t) :
    ∃ a b : ℕ→ℝ, ∀ x∈positions,∃ i∈range (refinedPieces t), |F x-(a i*x+b i)|≤1 := by
  let H := (2:ℝ)^1535/(2:ℝ)^t
  have hp : 0<H := by dsimp [H]; positivity
  have cost : ((U:ℝ)^2-lower)/H+H*limit t=(refinedPieces t:ℝ)*4 := by
    simp only [H,limit,U,lower,refinedPieces,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring_nf
  apply finite_cover positions (by norm_num [U,lower] : lower≤(U:ℝ)^2) hp
    (by unfold refinedPieces; positivity) (fun _ h => (mem_filter.mp h).2) dg bv
  exact (add_le_add_left (mul_le_mul_of_nonneg_left cap hp.le) _).trans_eq cost

theorem fractions {t : ℕ} (ht : t≤471) (F g : ℝ→ℝ)
    (dg : ∀ x∈domain,HasDerivWithinAt F (g x) domain x)
    (bv : BoundedVariationOn g domain) (cap : (eVariationOn g domain).toReal≤limit t)
    (a b : ℕ) (bp : 0<b) :
    2^(473-t)*(hits F a b 1).card<eligible.card ∧ 2^(471-t)*(properHits F 1).card<eligible.card := by
  obtain ⟨α,β,lines⟩ := bounded_menu t F g dg bv cap
  let I := range (refinedPieces t)
  have fixed : 2^(473-t)*(refinedPieces t)=(2:ℕ)^984 := by rw [refinedPieces,←pow_add]; congr 1; omega
  have proper : 2^(471-t)*(refinedPieces t)=(2:ℕ)^982 := by rw [refinedPieces,←pow_add]; congr 1; omega
  have via {z : ℕ×ℕ} (el : z∈eligible) {s : ℝ} (fit : |s-F ((z.1:ℝ)*z.2)|≤1) :
      ∃ i∈I, |s-(α i*((z.1:ℝ)*z.2)+β i)|≤(2:ℕ) := by
    obtain ⟨i,im,close⟩ := lines _ (eligible_pos el)
    exact ⟨i,im,(abs_sub_le ..).trans ((add_le_add fit close).trans (by norm_num))⟩
  constructor
  · have sub : hits F a b 1⊆AffineProductCoverage.menu I a b α β 2 := by
      intro z zm
      rw [hits,mem_filter] at zm
      obtain ⟨i,im,near⟩ := via zm.1 (s:=a*(z.1:ℝ)+b*z.2) (by simpa only [Nat.cast_one] using zm.2)
      rw [AffineProductCoverage.menu,mem_biUnion]
      exact ⟨i,im,by rw [AffineProductCoverage.fitted,mem_filter]; exact ⟨zm.1,near⟩⟩
    have count := AffineProductCoverage.menu_bound I a b bp α β 2
    simp only [I,card_range] at count
    apply AffineProductCoverage.all_pairs_fraction ((card_le_card sub).trans count)
    rw [←Nat.mul_assoc (2^(473-t)),fixed]
    decide +kernel
  · have sub : properHits F 1⊆AffineProductCoverage.proper I α β 2 := by
      intro z zm
      rw [properHits,mem_filter] at zm
      obtain ⟨el,x,y,prod,nt,pr,fit⟩ := zm
      obtain ⟨i,im,near⟩ := via el (s:=(x:ℝ)+y) (by simpa only [Nat.cast_one] using fit)
      rw [AffineProductCoverage.proper,mem_filter]
      exact ⟨el,i,im,x,y,prod,nt,pr,near⟩
    have count := AffineProductCoverage.proper_bound I α β 2
    simp only [I,card_range] at count
    apply AffineProductCoverage.all_pairs_fraction ((card_le_card sub).trans count)
    rw [Nat.mul_left_comm (2^(471-t)) 4,←Nat.mul_assoc (2^(471-t)),proper]
    decide +kernel

end PrimeFactors.VariationProductPrediction
