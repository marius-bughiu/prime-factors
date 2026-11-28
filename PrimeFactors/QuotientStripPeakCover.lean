import PrimeFactors.QuotientStripCoverLower
import PrimeFactors.QuotientStripTraceWitnesses

/-!
# Largest live trace row in a complete real-ratio cover

For a finite cover of [1,2], bound the number of visits and the largest
individual row separately. Short bins cover at most three quarters of the
interval. A wide bin with few live sums must stay close to a rational with
bounded denominator. The total measure of those rational bands bounds the
remaining quarter. No upper bound on either trace weight is required.

Different bins may reuse a key arbitrarily. Any map injective on each row
therefore gives a lower bound on visits plus the total number of distinct
keys. The discriminant corollary counts all live integer labels before any
further screens. The cover is required to contain every real ratio in [1,2].
-/

namespace PrimeFactors.QuotientStripPeakCover
open MeasureTheory Finset QuotientStripTraceWidth QuotientStripTraceWitnesses QuotientStripCoverBudget
open scoped Classical

/-- V bounds the number of intervals. C independently bounds one plus the
number of live labels of each wide interval. Traces of different weight
pairs can be shared without any restriction. -/
theorem separate {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {K V C : ℝ} (kp : 0<K) (cp : 1≤C) (visits : (bins.card:ℝ)≤V)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (peak : ∀ i∈bins, 72≤K*(hi i-lo i) →
      ((liveLabels K (lo i) (hi i) (a i) (b i)).card:ℝ)+1≤C)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    K^2≤1281593*V^3*C^2 := by
  classical
  obtain ⟨j,jm,_⟩ := covers 1 (by norm_num)
  have v1 : 1≤V := (by exact_mod_cast (card_pos.mpr ⟨j,jm⟩ : 0<bins.card) :
    (1:ℝ)≤(bins.card:ℝ)).trans visits
  have vp : 0<V := by linarith
  have cpos : 0<C := by linarith
  by_cases small : K<352*C*V
  · have sq := pow_le_pow_left₀ kp.le small.le 2
    have bump := mul_nonneg (mul_nonneg (sq_nonneg V) (sq_nonneg C)) (sub_nonneg.mpr v1)
    nlinarith only [sq,bump,mul_nonneg (sq_nonneg V) (sq_nonneg C)]
  have large := le_of_not_gt small
  have scale : 96*V≤K := by nlinarith only [large,mul_le_mul_of_nonneg_right cp vp.le,vp]
  let ε := 352*C*V/K
  let H := 4096*C*V^2/(9*K)
  let B := ⌊H⌋₊
  have ep : 0≤ε := by dsimp [ε]; positivity
  have tiny : ε≤1 := (div_le_one kp).mpr large
  have Bmax : (B:ℝ)≤H := Nat.floor_le (by dsimp [H]; positivity)
  obtain ⟨U,within,mass,near⟩ := QuotientStripCoverLower.rational_bands B ep tiny
  let short := bins.filter fun i => 4*V*(hi i-lo i)<3
  have lengths : (∑ i∈short,(hi i-lo i))≤3/4 := by
    have price (i : ι) (im : i∈short) : hi i-lo i≤3/(4*V) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [(mem_filter.mp im).2.le]
    have count : (short.card:ℝ)≤V := (by exact_mod_cast card_le_card (filter_subset _ bins :
      short⊆bins) : (short.card:ℝ)≤(bins.card:ℝ)).trans visits
    calc _ ≤ ∑ _i∈short,3/(4*V) := sum_le_sum price
         _ = (short.card:ℝ)*(3/(4*V)) := by simp
         _ ≤ V*(3/(4*V)) := mul_le_mul_of_nonneg_right count (by positivity)
         _ = 3/4 := by field_simp; ring
  have total := QuotientStripCoverLower.total_length short lo hi
    (fun i im => valid i (mem_filter.mp im).1) within (by
      intro ρ inRange
      obtain ⟨i,im,inside⟩ := covers ρ inRange
      by_cases narrow : i∈short
      · exact Or.inl ⟨i,narrow,inside⟩
      · right
        let δ := hi i-lo i
        have full : 3≤4*V*δ := le_of_not_gt (fun h => narrow (mem_filter.mpr ⟨im,h⟩))
        have dp : 0≤δ := sub_nonneg.mpr (valid i im).2.1
        have room : 72≤K*δ := by nlinarith only [full,mul_le_mul_of_nonneg_right scale dp]
        obtain ⟨l,h,li,ui,_,lh,_,_,_⟩ := QuotientStripPellWidth.rounded_center kp
          (valid i im).1 (valid i im).2.1 (valid i im).2.2 room
        have dom : firstX K (hi i)≤lastX K (lo i) := by exact_mod_cast li.trans (lh.trans ui)
        have charged : (labels K (lo i) (hi i) (a i) (b i):ℝ)+1≤C := by
          simpa only [liveLabels,if_pos dom,QuotientStripAdaptiveTrace.enclosure,labels] using peak i im room
        have wc := (label_constraints (a:=a i) (b:=b i) kp (valid i im).1 (valid i im).2.1
          (valid i im).2.2 room).1
        have mc := at_ratio (a:=a i) (b:=b i) kp (valid i im).1 inside.1 inside.2 (valid i im).2.2 room
        change (b i:ℝ)*K*δ^2<_ at wc
        change K*δ*|(a i:ℝ)-b i*ρ|<_ at mc
        have w' : (b i:ℝ)*K*δ^2<256*C := wc.trans_le (mul_le_mul_of_nonneg_left charged (by norm_num))
        have m' : K*δ*|(a i:ℝ)-b i*ρ|<264*C := mc.trans_le (mul_le_mul_of_nonneg_left charged (by norm_num))
        have close : |(a i:ℝ)-b i*ρ|<ε := by
          apply (lt_div_iff₀ kp).mpr
          have one := mul_le_mul_of_nonneg_left full (mul_nonneg kp.le (abs_nonneg ((a i:ℝ)-b i*ρ)))
          have two := mul_lt_mul_of_pos_right m' (by positivity : 0<4*V)
          nlinarith only [one,two]
        have bp : 0<b i := by
          by_contra! hn
          have z : b i=0 := by omega
          have ap : (1:ℝ)≤a i := by exact_mod_cast (show 1≤a i by have h := weights i im; omega)
          simp only [z,Nat.cast_zero,zero_mul,sub_zero,abs_of_nonneg (Nat.cast_nonneg (a i) : 0≤(a i:ℝ))] at close
          linarith only [close,tiny,ap]
        have cap : (b i:ℝ)≤H := by
          apply (le_div_iff₀ (by positivity : 0<9*K)).mpr
          have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) full 2
          have one := mul_le_mul_of_nonneg_left sq (by positivity : 0≤(b i:ℝ)*K)
          have two := mul_lt_mul_of_pos_right w' (by positivity : 0<16*V^2)
          nlinarith only [one,two]
        exact near ρ inRange (a i) (b i) bp (Nat.le_floor cap) close)
  have upper := mass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Bmax (by norm_num)) ep)
  have quarter : 1/4≤2*H*ε := by linarith only [total,lengths,upper]
  have multiplied := mul_le_mul_of_nonneg_right quarter (sq_nonneg K)
  have identity : 2*H*ε*K^2=(2883584/9)*C^2*V^3 := by dsimp [H,ε]; field_simp; ring
  rw [identity] at multiplied
  nlinarith only [multiplied,mul_nonneg (sq_nonneg C) (show 0≤V^3 by positivity)]

/-- Trading visits against a maximum per-bin count gives a fifth power of their total. -/
theorem fifth (V C : ℕ) : 16*V^3*C^2≤(V+C)^5 := by
  have balanced : 4*V*C≤(V+C)^2 := by
    have h := sq_nonneg ((V:ℤ)-(C:ℤ))
    exact_mod_cast (show 4*(V:ℤ)*C≤(V+C)^2 by nlinarith only [h])
  have square := Nat.pow_le_pow_left balanced 2
  have bump := Nat.mul_le_mul (show V≤V+C by omega) square
  nlinarith only [bump]

/-- A labeling may key only by the sum, the multiplier and sum, or use any
other mapping. Injectivity is required only inside one fixed bin. -/
theorem keys_full_width {ι α : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {N : ℕ} (lower : 2^2047≤N) (U : Finset α) (key : ι→ℤ→α)
    (locally_injective : ∀ i∈bins, Set.InjOn (key i)
      (↑(liveLabels (Real.sqrt N) (lo i) (hi i) (a i) (b i)):Set ℤ))
    (contains : ∀ i∈bins, ∀ z∈liveLabels (Real.sqrt N) (lo i) (hi i) (a i) (b i), key i z∈U)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^406<bins.card+U.card := by
  have np : 0<N := (by positivity : 0<(2:ℕ)^2047).trans_le lower
  have kp : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast np)
  have cap (i : ι) (im : i∈bins) :
      (liveLabels (Real.sqrt N) (lo i) (hi i) (a i) (b i)).card≤U.card :=
    card_le_card_of_injOn (key i) (contains i im) (locally_injective i im)
  let V := bins.card
  let C := U.card+1
  have bound := separate bins lo hi a b (V:=(V:ℝ)) (C:=(C:ℝ)) kp
    (by exact_mod_cast Nat.le_add_left 1 U.card) (le_refl _) valid weights
    (fun i im _ => by exact_mod_cast Nat.add_le_add_right (cap i im) 1) covers
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at bound
  have price : N≤1281593*V^3*C^2 := by exact_mod_cast bound
  have expand := fifth V C
  by_contra! sam
  have total : V+C≤2^406+1 := by dsimp only [V,C]; omega
  have combine := (Nat.mul_le_mul_left 16 (lower.trans price)).trans
    (show 16*(1281593*V^3*C^2)≤1281593*(V+C)^5 by nlinarith only [Nat.mul_le_mul_left 1281593 expand])
  exact (by decide +kernel : ¬ (16:ℕ)*2^2047≤1281593*(2^406+1)^5)
    (combine.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total 5)))

/-- Global keys after taking the union over all bins. The union charges each
distinct key once. -/
noncomputable def keySet {ι α : Type*} [DecidableEq α] (bins : Finset ι)
    (K : ℝ) (lo hi : ι→ℝ) (a b : ι→ℕ) (key : ι→ℤ→α) : Finset α :=
  bins.biUnion fun i => (liveLabels K (lo i) (hi i) (a i) (b i)).image (key i)

/-- Direct form for the union of the actual keys, without a supplied superset. -/
theorem keySet_full_width {ι α : Type*} [DecidableEq α] (bins : Finset ι)
    (lo hi : ι→ℝ) (a b : ι→ℕ) {N : ℕ} (lower : 2^2047≤N) (key : ι→ℤ→α)
    (locally_injective : ∀ i∈bins, Set.InjOn (key i)
      (↑(liveLabels (Real.sqrt N) (lo i) (hi i) (a i) (b i)):Set ℤ))
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^406<bins.card+(keySet bins (Real.sqrt N) lo hi a b key).card := by
  exact keys_full_width bins lo hi a b lower _ key locally_injective
    (fun i im z zm => mem_biUnion.mpr ⟨i,im,mem_image_of_mem _ zm⟩) valid weights covers

end PrimeFactors.QuotientStripPeakCover
