import PrimeFactors.MeanSquarePrimePartners

/-! Translate the discretization of a single Selberg integral, keeping its
integrand, dilation parameter and integration domain fixed for every shift. -/
namespace PrimeFactors.FixedRatioShiftedPrimeSlabs
open Finset MeasureTheory InteriorBatchPopulation
open MeanSquarePrimePartners (H δ center mass window errorSq SelbergEstimate)
open private interior_bounds log_bound from PrimeFactors.MeanSquarePrimePartners
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

noncomputable def offsets : Finset ℤ := Icc (-1152) 1152
noncomputable def shiftedCenter (j : ℤ) (p : ℕ) : ℝ := center p + j * (H+1:ℕ)
noncomputable def slab (j : ℤ) (p : ℕ) : Set ℝ := Set.Ico (shiftedCenter j p) (shiftedCenter j p+1)
noncomputable def partners (j : ℤ) (p : ℕ) : Finset ℕ := window (shiftedCenter j p) (shiftedCenter j p+H+1)
noncomputable def poor (j : ℤ) := interior.filter fun p => (partners j p).card < 2^501
noncomputable def bad := offsets.biUnion poor
noncomputable def good := interior \ bad
attribute [local irreducible] InteriorBatchPopulation.interior firstPrimes partners poor window mass errorSq good bad offsets

private theorem slab_bounds {j : ℤ} (ad : j∈offsets) {p : ℕ} (hp : p∈interior)
    {t : ℝ} (ht : t∈slab j p) : (7:ℝ)/8*U ≤ t ∧ t≤U := by
  obtain ⟨lo,hi,_⟩ := interior_bounds hp
  obtain ⟨jl,jh⟩ := Finset.mem_Icc.mp (by simpa only [offsets] using ad)
  have pl : ((79*(U/128):ℕ):ℝ) ≤ p := by exact_mod_cast lo
  have ph : (p:ℝ) ≤ ((82*(U/128):ℕ):ℝ) := by exact_mod_cast hi
  have lo' : (-1152:ℝ)≤j := by exact_mod_cast jl
  have hi' : (j:ℝ)≤1152 := by exact_mod_cast jh
  obtain ⟨tl,th⟩ := ht
  simp only [shiftedCenter,center] at tl th
  norm_num [H,U] at pl ph tl th ⊢
  have pLow : (79*((2:ℝ)^1024/128))≤p := by norm_num; exact_mod_cast pl
  have pHigh : (p:ℝ)≤82*((2:ℝ)^1024/128) := by norm_num; exact_mod_cast ph
  constructor <;> linarith only [pLow,pHigh,tl,th,lo',hi']

private theorem large_error {j : ℤ} (ad : j∈offsets) {p : ℕ} (hp : p ∈ poor j) {t : ℝ} (ht : t∈slab j p) :
    (2:ℝ)^1022 ≤ errorSq t := by
  obtain ⟨member,small⟩ := Finset.mem_filter.mp (by simpa only [poor] using hp)
  obtain ⟨tl,tu⟩ := slab_bounds ad member ht
  have scale : δ*(U:ℝ) = H := by norm_num [δ,H,U]
  have incl : window t (t+δ*t) ⊆ partners j p := by
    intro q hq
    rw [partners,window]
    obtain ⟨bounds,prime,lo,hi⟩ := Finset.mem_filter.mp (by simpa only [window] using hq)
    have upper := mul_le_mul_of_nonneg_left tu (by positivity : 0≤δ)
    rw [scale] at upper
    exact Finset.mem_filter.mpr ⟨bounds,prime,lt_of_le_of_lt ht.1 lo,hi.trans (by linarith only [ht.2,upper])⟩
  have weight : mass t (t+δ*t) ≤ ((window t (t+δ*t)).card:ℝ)*768 := by
    rw [mass]
    calc
      _ ≤ ∑ _q ∈ window t (t+δ*t), (768:ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hq,prime,_⟩ := Finset.mem_filter.mp (by simpa only [window] using hq)
        exact log_bound (Finset.mem_Icc.mp hq).2 prime.pos
      _ = _ := by simp
  have size : ((window t (t+δ*t)).card:ℝ) < (2:ℝ)^501 := by
    exact_mod_cast (Finset.card_le_card incl).trans_lt small
  have floor := mul_le_mul_of_nonneg_left tl (by positivity : 0≤δ)
  have lower : (2:ℝ)^511 ≤ δ*t - mass t (t+δ*t) := by
    calc
      _ = δ*((7:ℝ)/8*U) - (2:ℝ)^501*768 := by norm_num [δ,U,H]
      _ ≤ _ := sub_le_sub floor (weight.trans (mul_le_mul_of_nonneg_right size.le (by norm_num)))
  have sq := pow_le_pow_left₀ (by positivity) lower 2
  calc
    _ = ((2:ℝ)^511)^2 := by norm_num
    _ ≤ _ := sq
    _ = _ := by unfold errorSq; ring

/-- Fewer than 2^542 of the interior primes have fewer than 2^501 partners. -/
theorem exceptional_count (estimate : SelbergEstimate) {j : ℤ} (ad : j∈offsets) : (poor j).card < 2^542 := by
  classical
  obtain ⟨int,upper⟩ := estimate
  let domain := Set.Icc (1:ℝ) (U:ℝ)
  have subset (p) (hp : p∈poor j) : slab j p ⊆ domain := by
    intro t ht
    obtain ⟨lo,hi⟩ := slab_bounds ad (Finset.mem_filter.mp (by simpa only [poor] using hp)).1 ht
    exact ⟨le_trans (by norm_num [U]) lo,hi⟩
  have disj : Set.Pairwise (poor j : Set ℕ) (fun p q => Disjoint (slab j p) (slab j q)) := by
    intro p _ q _ neq
    apply Set.disjoint_left.mpr
    intro t hp hq
    obtain ⟨pl,ph⟩ := hp
    obtain ⟨ql,qh⟩ := hq
    simp only [shiftedCenter,center] at pl ph ql qh
    rcases lt_or_gt_of_ne neq with lt|gt
    · have : (p:ℝ)+1≤q := by exact_mod_cast lt
      linarith
    · have : (q:ℝ)+1≤p := by exact_mod_cast gt
      linarith
  have integrate (p) (hp : p∈poor j) : IntegrableOn errorSq (slab j p) := int.mono_set (subset p hp)
  have one (p) (hp : p∈poor j) : (2:ℝ)^1022 ≤ ∫ t in slab j p, errorSq t := by
    have h := setIntegral_ge_of_const_le (μ := volume) measurableSet_Ico
      (by simp [Real.volume_Ico]) (fun t ht => large_error ad hp (show t ∈ slab j p from ht)) (integrate p hp)
    simpa [Real.volume_real_Ico] using h
  have into : (⋃ p ∈ poor j, slab j p) ⊆ domain := Set.iUnion₂_subset subset
  have bound : ((poor j).card:ℝ)*(2:ℝ)^1022 ≤ ∫ t in domain, errorSq t := by
    calc
      _ = ∑ _p ∈ poor j, (2:ℝ)^1022 := by simp
      _ ≤ ∑ p ∈ poor j, ∫ t in slab j p, errorSq t := Finset.sum_le_sum (fun p hp => one p hp)
      _ = ∫ t in ⋃ p ∈ poor j, slab j p, errorSq t := (integral_finset_biUnion (poor j)
        (fun _ _ => measurableSet_Ico) disj integrate).symm
      _ ≤ _ := setIntegral_mono_set int (ae_of_all _ (fun t => by unfold errorSq; exact sq_nonneg _)) into.eventuallyLE
  have L : Real.log (U:ℝ) ≤ 1024 := (log_bound (q:=U) (by omega) (by norm_num [U])).trans (by norm_num)
  have Lsq := pow_le_pow_left₀ (Real.log_nonneg (by norm_num [U])) L 2
  have mult := mul_le_mul_of_nonneg_left Lsq (by positivity : (0:ℝ)≤202*δ*(U:ℝ)^2)
  have bound' := bound.trans_lt upper
  have final : ((poor j).card:ℝ) < (2:ℝ)^542 := by
    apply (mul_lt_mul_right (show (0:ℝ)<2^1022 by positivity)).mp
    exact bound'.trans (mult.trans_lt (by norm_num [δ,U,H]))
  exact_mod_cast final


theorem bad_count (estimate : SelbergEstimate) : bad.card < 2^554 := by
  have cap := card_biUnion_le_card_mul offsets poor (n:=2^542) fun _ h => (exceptional_count estimate h).le
  have size : offsets.card=2305 := by rw [offsets,Int.card_Icc]; decide +kernel
  rw [size] at cap
  rw [bad]
  exact cap.trans_lt (by decide +kernel)

theorem simultaneous (estimate : SelbergEstimate) (supply : 2^1009 < interior.card) :
    2^1008 < good.card ∧ ∀ p∈good, p∈interior ∧ ∀ j∈offsets, 2^501≤(partners j p).card := by
  classical
  have cap := bad_count estimate
  have cover : interior ⊆ good ∪ bad := by
    intro p pm
    by_cases hb : p∈bad
    · exact mem_union.mpr (Or.inr hb)
    · exact mem_union.mpr (Or.inl (by rw [good]; exact mem_sdiff.mpr ⟨pm,hb⟩))
  have add := (card_le_card cover).trans (card_union_le good bad)
  refine ⟨by omega,?_⟩
  intro p pm
  rw [good,mem_sdiff] at pm
  obtain ⟨pr,out⟩ := pm
  refine ⟨pr,?_⟩
  intro j jm
  by_contra! ht
  apply out
  rw [bad,mem_biUnion]
  exact ⟨j,jm,by rw [poor,mem_filter]; exact ⟨pr,ht⟩⟩

end PrimeFactors.FixedRatioShiftedPrimeSlabs
