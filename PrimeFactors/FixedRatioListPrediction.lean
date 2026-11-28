import PrimeFactors.FixedRatioListPacking

/-! A predictor sees the smaller prime and a prefix of the 2,048-bit product.
On one side of the ratio 3:2, many distinct partner-prime windows share the
same prefix. Every guessed rank can cover at most two of these windows at
the indicated tolerance. The population bounds use the finite prime-count
estimates in the hypotheses of `narrow`, `wide` and `fractions`. -/
namespace PrimeFactors.FixedRatioListPrediction
open Finset FixedRatioListPacking FixedRatioBandRanks
open QuotientStripFixedRationalPrimeBand (radius hits mem_hits)
open FixedRatioRankPopulation (anchor_count good_supply)
open FixedRatioProductPrefix (onSide)
open FixedRatioShiftedPrimeSlabs (good partners selectedPartners offsets)
open FixedRatioShiftedMembership (side)
open MeanSquarePrimePartners (H SelbergEstimate)
open FixedRatioBandPopulationShare (RangeTable)
open private combine from PrimeFactors.FixedRatioPrefixPrediction
open private displacement from PrimeFactors.FixedRatioProductPrefix
open private interior_bounds from PrimeFactors.MeanSquarePrimePartners
open private prime_data from PrimeFactors.FixedRatioBandPopulationShare
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] good hits position partners offsets MixedPrefixSample.eligible
  InteriorBatchPopulation.interior MixedPrefixSample.primes

private def idx (upper : Bool) (j : ℕ) : ℤ := if upper then j else -(j:ℤ)-1

private theorem inject (u : Bool) : Function.Injective (idx u) := by
  intro a b eqn
  cases u <;> simp [idx] at eqn <;> omega

private theorem in_side (u : Bool) {j m n : ℕ} (lo : m≤j) (hi : j<n) : side m n (idx u j) := by
  cases u <;> simp [side,idx] <;> omega

private theorem in_prefix (u : Bool) {j C : ℕ} (hi : j<C) : onSide u C (idx u j) := by
  cases u <;> simp [onSide,idx] <;> omega

/-- Miss a finite list if every guessed rank is outside the allowed tolerance. -/
noncomputable def misses (w d e : ℕ) (f : ℕ → ℕ → Finset ℤ) : Finset (ℕ × ℕ) :=
  (hits w).filter fun t => ∀ g∈f t.1 (t.1*t.2/d), (e:ℤ)< |position t.1 t.2 w-g|

/-- Counting any subset of the covered prime pairs counts distinct public
products, in particular when the subset is the predictor's misses. -/
theorem distinct_products {w : ℕ} {s : Finset (ℕ × ℕ)} (sub : s ⊆ hits w) :
    (s.image (fun t => t.1*t.2)).card = s.card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h ⟨r,t⟩ k (eqn : p*q=r*t)
  obtain ⟨pp,_,pq,_⟩ := QuotientStripFixedRationalPrimeBand.hit_spec (sub (mem_coe.mp h))
  obtain ⟨rp,tp,rt,_⟩ := QuotientStripFixedRationalPrimeBand.hit_spec (sub (mem_coe.mp k))
  obtain ⟨rfl,rfl⟩ := ordered_semiprime_pair_unique rp tp rt.le pq.le pp.one_lt eqn
  rfl

private theorem q_cap {p q w : ℕ} (covered : (p,q)∈hits w) : q≤2^1024 := by
  have el := (mem_hits.mp covered).1
  rw [MixedPrefixSample.eligible,MixedPrefixSample.sample,mem_filter] at el
  exact (prime_data (MixedPrefixSample.mem_ordered.mp el.1).2.1).2.2

private theorem separation {w e J C p : ℕ} {u : Bool} (width : w=5 ∨ w=15)
    (pm : p∈InteriorBatchPopulation.interior) (away : 2*e≤J)
    (included : ∀ {j q : ℕ}, j∈Ico J C → q∈partners (idx u j) p → (p,q)∈hits w)
    {a b q₁ q₂ : ℕ} (am : a∈Ico J C) (bm : b∈Ico J C) (apart : a+2≤b)
    (h₁ : q₁∈partners (idx u a) p) (h₂ : q₂∈partners (idx u b) p) :
    ((2*e:ℕ):ℤ)<position p q₂ w-position p q₁ w := by
  have ac := (mem_Ico.mp am).2
  have bc := (mem_Ico.mp bm).2
  have hpos := FixedRatioShiftedMembership.shift_bounds h₁ (in_side u a.le_refl (Nat.lt_succ_self a))
  have hfar := FixedRatioShiftedMembership.shift_bounds h₂ (in_side u b.le_refl (Nat.lt_succ_self b))
  have size : 0≤(2:ℝ)^512+1 := by positivity
  have ord : |(q₁:ℝ)-3*p/2|≤|(q₂:ℝ)-3*p/2| :=
    hpos.2.2.trans ((mul_le_mul_of_nonneg_right
      (show ((a+1:ℕ):ℝ)≤b by exact_mod_cast (show a+1≤b by omega)) size).trans hfar.2.1)
  have left := displacement (in_prefix u ac) h₁
  have right := displacement (in_prefix u bc) h₂
  have same : (3*(p:ℝ)/2≤q₁ ∧ q₁≤q₂) ∨ (q₂≤q₁ ∧ (q₁:ℝ)≤3*p/2) := by
    cases u with
    | true =>
      simp only [if_true] at left right
      rw [abs_of_nonneg left.1,abs_of_nonneg right.1] at ord
      exact Or.inl ⟨by linarith only [left.1],by exact_mod_cast (by linarith only [ord] : (q₁:ℝ)≤q₂)⟩
    | false =>
      simp only [Bool.false_eq_true,if_false] at left right
      rw [abs_of_nonpos (by linarith only [left.1]),abs_of_nonpos (by linarith only [right.1])] at ord
      exact Or.inr ⟨by exact_mod_cast (by linarith only [ord] : (q₂:ℝ)≤q₁),by linarith only [left.1]⟩
  have high := (interior_bounds pm).2.1
  have yc : 3*(p:ℝ)/2≤2^1024 := by
    have pl : (p:ℝ)≤82*((2:ℝ)^1024/128) := by norm_num [InteriorBatchPopulation.U] at high ⊢; exact_mod_cast high
    linarith only [pl]
  have x := included am h₁
  have y := included bm h₂
  exact actual_gap width x y yc (q_cap x) (q_cap y) same (away.trans (mem_Ico.mp am).1)
    apart (by simpa only [Nat.cast_add_one] using hpos.2.2) hfar.2.1

/-- A fixed anchor with a common prefix incurs a full cell of misses for
each cell that the M guesses cannot meet. -/
private theorem per_anchor {w d e J C M p : ℕ} (E : SelbergEstimate) (T : RangeTable)
    (f : ℕ→ℕ→Finset ℤ) (listCap : ∀ p k, (f p k).card≤M) (width : w=5∨w=15)
    (away : 2*e≤J) (cc : C≤1152) (pm : p∈good)
    (same : ∃ u : Bool, ∀ {j : ℤ} {q : ℕ}, onSide u C j → q∈partners j p → p*q/d=(3*p*p/2)/d)
    (included : ∀ {j q : ℕ} {u : Bool}, j∈Ico J C → q∈partners (idx u j) p → (p,q)∈hits w) :
    ∃ V : Finset ℕ, (C-J-2*M)*2^501≤V.card ∧ ∀ q∈V,(p,q)∈misses w d e f := by
  obtain ⟨u,word⟩ := same
  let obs (j : ℕ) := (partners (idx u j) p).image fun q => position p q w
  let guesses := f p ((3*p*p/2)/d)
  let failed := (Ico J C).filter fun j => ∀ g∈guesses, ∀ x∈obs j, (e:ℤ)< |x-g|
  let K := failed.image (idx u)
  have interior := (mem_sdiff.mp (by simpa only [good] using pm)).1
  have pack : C-J-2*guesses.card≤failed.card := by
    apply list_cells
    intro a b x y am bm apart xm ym
    obtain ⟨q₁,h₁,rfl⟩ := mem_image.mp xm
    obtain ⟨q₂,h₂,rfl⟩ := mem_image.mp ym
    exact separation width interior away (fun jm qm => included jm qm) am bm apart h₁ h₂
  have Ksub : K⊆offsets := by
    intro z zm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp zm
    have c := (mem_Ico.mp (mem_filter.mp jm).1).2
    exact FixedRatioShiftedPrimeSlabs.shell_subset (m:=0) cc (FixedRatioShiftedPrimeSlabs.mem_shellOffsets.mpr
      (in_side u (Nat.zero_le _) c))
  have size : C-J-2*M ≤ K.card := by
    have max := listCap p ((3*p*p/2)/d)
    change guesses.card≤M at max
    rw [show K.card=failed.card from card_image_of_injective _ (inject u)]
    omega
  refine ⟨selectedPartners K p,(Nat.mul_le_mul_right _ size).trans
    ((FixedRatioShiftedPrimeSlabs.per_anchor E (anchor_count T) K Ksub).2 p pm),?_⟩
  intro q qm
  rw [selectedPartners] at qm
  obtain ⟨z,zm,selected⟩ := mem_biUnion.mp qm
  obtain ⟨j,jm,rfl⟩ := mem_image.mp zm
  obtain ⟨jrange,already⟩ := mem_filter.mp jm
  have sharedWord := word (in_prefix u (mem_Ico.mp jrange).2) selected
  simp only [misses, mem_filter]
  refine ⟨included jrange selected,?_⟩
  change ∀ g ∈ f p (p*q/d), (e:ℤ) < |position p q w-g|
  rw [sharedWord]
  exact fun g gm => already g gm _ (mem_image_of_mem _ selected)

/-- Every list of at most 64 guesses using the top 503 bits and the smaller
prime misses by at least 97 on more than 2^1516 directly covered inputs. -/
theorem narrow (E : SelbergEstimate) (A : RangeTable) (f : ℕ→ℕ→Finset ℤ)
    (cap : ∀ p k, (f p k).card≤64) : 2^1516<(misses 5 (2^1545) 96 f).card := by
  rw [show (2:ℕ)^1516=2^1009*((384-192-2*64)*2^501) by decide +kernel]
  apply (Nat.mul_lt_mul_of_pos_right (good_supply E A) (by decide +kernel)).trans_le
  apply combine
  intro p pm
  have anchor := (mem_sdiff.mp (by simpa only [good] using pm)).1
  apply per_anchor (J:=192) (C:=384) E A f cap (Or.inl rfl) (by decide) (by decide) pm
    (FixedRatioProductPrefix.same_503 anchor)
  intro j q u jr qm
  have ix := in_side u (Nat.zero_le _) (mem_Ico.mp jr).2
  exact (FixedRatioShiftedMembership.row (L:=0) (T:=84261) anchor qm ix (Or.inl rfl)
    (by decide) (by norm_num [radius]) (by decide +kernel) (by decide +kernel)).1

/-- Every list of at most 256 guesses using the top 501 bits and the smaller
prime misses by at least 257 on more than 2^1517 directly covered inputs. -/
theorem wide (E : SelbergEstimate) (A : RangeTable) (f : ℕ→ℕ→Finset ℤ)
    (cap : ∀ p k, (f p k).card≤256) : 2^1517<(misses 15 (2^1547) 256 f).card := by
  rw [show (2:ℕ)^1517=2^1009*((1152-512-2*256)*2^501) by decide +kernel]
  apply (Nat.mul_lt_mul_of_pos_right (good_supply E A) (by decide +kernel)).trans_le
  apply combine
  intro p pm
  have anchor := (mem_sdiff.mp (by simpa only [good] using pm)).1
  apply per_anchor (J:=512) (C:=1152) E A f cap (Or.inr rfl) (by decide) (by decide) pm
    (FixedRatioProductPrefix.same_501 anchor)
  intro j q u jr qm
  have ix := in_side u (Nat.zero_le _) (mem_Ico.mp jr).2
  exact (FixedRatioShiftedMembership.row (L:=0) (T:=758346) anchor qm ix (Or.inr rfl)
    (by decide) (by norm_num [radius]) (by decide +kernel) (by decide +kernel)).1

/-- Fractions within each directly covered population, for arbitrary lists
chosen using just the indicated prefix and, optionally, the smaller prime. -/
theorem fractions (E : SelbergEstimate) (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    (f g : ℕ→ℕ→Finset ℤ) (fm : ∀ p k, (f p k).card≤64) (gm : ∀ p k, (g p k).card≤256) :
    (hits 5).card<700*(misses 5 (2^1545) 96 f).card ∧ (hits 15).card<1050*(misses 15 (2^1547) 256 g).card := by
  obtain ⟨d₁,d₂⟩ := FixedRatioCoveredDenominator.covered A bt
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=1500)
    exact d₁.trans_le ((by decide +kernel : InteriorBatchPopulation.U*H≤1500*(700*2^1516)).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (narrow E A f fm).le)))
  · apply Nat.lt_of_mul_lt_mul_left (a:=500)
    exact d₂.trans_le ((by decide +kernel : InteriorBatchPopulation.U*H≤500*(1050*2^1517)).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (wide E A g gm).le)))

end PrimeFactors.FixedRatioListPrediction
