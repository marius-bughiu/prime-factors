import PrimeFactors.QuotientStripPeakCover

/-!
# Real ratio length reached by a finite collection of trace bins

The bins can be the prefix reached on a given product. Their union may overlap
or leave gaps. The bounds measure its Lebesgue length in `[1,2]`, and make no
assumption about the distribution of actual factor ratios.
-/

namespace PrimeFactors.QuotientStripPeakCoverage
open MeasureTheory Finset QuotientStripTraceWidth QuotientStripTraceWitnesses QuotientStripCoverBudget
open scoped Classical

/-- The union of the closed bins, counting overlaps once. -/
def region {ι : Type*} (s : Finset ι) (lo hi : ι→ℝ) : Set ℝ :=
  ⋃ i∈s, Set.Icc (lo i) (hi i)

private theorem within {ι : Type*} (s : Finset ι) (lo hi : ι→ℝ)
    (valid : ∀ i∈s, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2) : region s lo hi ⊆ Set.Icc 1 2 := by
  intro ρ inc
  obtain ⟨i,im,inside⟩ := by simpa only [region,Set.mem_iUnion,exists_prop] using inc
  exact ⟨(valid i im).1.trans inside.1,inside.2.trans (valid i im).2.2⟩

private theorem length_le {ι : Type*} (s : Finset ι) (lo hi : ι→ℝ)
    (valid : ∀ i∈s, lo i≤hi i) : volume.real (region s lo hi)≤∑ i∈s,(hi i-lo i) :=
  (measureReal_biUnion_finset_le s _).trans (sum_le_sum fun i im =>
    (Real.volume_real_Icc_of_le (valid i im)).le)

/-- A bin of width at least `3/(4W)` with at most `C−1` live labels lies near
one rational. Using the width threshold directly keeps its denominator bound
linear in `C`. -/
private theorem near_rational {K W C lo hi ρ : ℝ} {a b : ℕ} (wp : 0<W) (cp : 1≤C)
    (scale : 352*C*W≤K) (one : 1≤lo) (rl : lo≤ρ) (rh : ρ≤hi) (two : hi≤2)
    (weights : 0<a+b) (wide : 3≤4*W*(hi-lo))
    (peak : 72≤K*(hi-lo) → ((liveLabels K lo hi a b).card:ℝ)+1≤C) :
    0<b ∧ (b:ℝ)≤4096*C*W^2/(9*K) ∧ |(a:ℝ)-b*ρ|<352*C*W/K := by
  have cpos : 0<C := by linarith
  have kp : 0<K := (by positivity : 0<352*C*W).trans_le scale
  have room : 72≤K*(hi-lo) := by
    have big : 96*W≤K := by nlinarith only [scale,mul_le_mul_of_nonneg_right cp wp.le,wp]
    nlinarith only [wide,mul_le_mul_of_nonneg_right big (sub_nonneg.mpr (rl.trans rh))]
  obtain ⟨l,h,li,ui,_,lh,_,_,_⟩ := QuotientStripPellWidth.rounded_center kp one (rl.trans rh) two room
  have dom : firstX K hi≤lastX K lo := by exact_mod_cast li.trans (lh.trans ui)
  have charged : (labels K lo hi a b:ℝ)+1≤C := by
    simpa only [liveLabels,if_pos dom,QuotientStripAdaptiveTrace.enclosure,labels] using peak room
  have wc := (label_constraints (a:=a) (b:=b) kp one (rl.trans rh) two room).1
  have mc := at_ratio (a:=a) (b:=b) kp one rl rh two room
  have w' := wc.trans_le (mul_le_mul_of_nonneg_left charged (by norm_num))
  have m' := mc.trans_le (mul_le_mul_of_nonneg_left charged (by norm_num))
  have close : |(a:ℝ)-b*ρ|<352*C*W/K := by
    apply (lt_div_iff₀ kp).mpr
    have low := mul_le_mul_of_nonneg_left wide (mul_nonneg kp.le (abs_nonneg ((a:ℝ)-b*ρ)))
    nlinarith only [low,mul_lt_mul_of_pos_right m' (by positivity : 0<4*W)]
  refine ⟨?_,?_,close⟩
  · by_contra! hn
    have z : b=0 := by omega
    have ap : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
    have tiny := (div_le_one kp).mpr scale
    simp only [z,Nat.cast_zero,zero_mul,sub_zero,abs_of_nonneg (Nat.cast_nonneg a : 0≤(a:ℝ))] at close
    linarith only [close,tiny,ap]
  · apply (le_div_iff₀ (by positivity : 0<9*K)).mpr
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) wide 2
    have low := mul_le_mul_of_nonneg_left sq (by positivity : 0≤(b:ℝ)*K)
    nlinarith only [low,mul_lt_mul_of_pos_right w' (by positivity : 0<16*W^2)]

/-- If `V` bounds the number of visited bins and `C` bounds one plus each
wide bin's live label count, their actual union length `α` satisfies
`K² α⁴ ≤ 1281593 V³ C²`. This includes the empty collection and zero-length
bins. The choice of bins and weights may depend on `K`. -/
theorem partial_cover {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {K V C : ℝ} (kp : 0<K) (cp : 1≤C) (visits : (bins.card:ℝ)≤V)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (peak : ∀ i∈bins, 72≤K*(hi i-lo i) →
      ((liveLabels K (lo i) (hi i) (a i) (b i)).card:ℝ)+1≤C) :
    K^2*(volume.real (region bins lo hi))^4≤1281593*V^3*C^2 := by
  classical
  let α := volume.real (region bins lo hi)
  change K^2*α^4≤_
  have va : 0≤V := (Nat.cast_nonneg bins.card).trans visits
  have cpos : 0<C := by linarith
  have an : 0≤α := measureReal_nonneg
  have contained := within bins lo hi valid
  have a1 : α≤1 := by
    have bound := measureReal_mono (μ:=volume) contained (by simp [Real.volume_Icc])
    norm_num [Real.volume_real_Icc] at bound
    exact bound
  by_cases az : α=0
  · simp only [az,zero_pow (by decide : 4≠0),mul_zero]; positivity
  have ap := lt_of_le_of_ne an (Ne.symm az)
  have bp : bins.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro empty
    exact az (by simp [α,region,empty])
  have v1 : 1≤V := (by exact_mod_cast (card_pos.mpr bp : 0<bins.card) :
    (1:ℝ)≤(bins.card:ℝ)).trans visits
  have vp : 0<V := by linarith
  let W := V/α
  have wp : 0<W := by dsimp [W]; positivity
  have w1 : 1≤W := (le_div_iff₀ ap).mpr (by linarith)
  have reduced : K^2*α≤1281593*W^3*C^2 := by
    by_cases small : K<352*C*W
    · have sq := pow_le_pow_left₀ kp.le small.le 2
      have bump := mul_nonneg (mul_nonneg (sq_nonneg W) (sq_nonneg C)) (sub_nonneg.mpr w1)
      nlinarith only [mul_le_mul_of_nonneg_left a1 (sq_nonneg K),sq,bump,
        mul_nonneg (sq_nonneg W) (sq_nonneg C)]
    have scale := le_of_not_gt small
    let ε := 352*C*W/K
    let H := 4096*C*W^2/(9*K)
    let B := ⌊H⌋₊
    have ep : 0≤ε := by dsimp [ε]; positivity
    have Bmax : (B:ℝ)≤H := Nat.floor_le (by dsimp [H]; positivity)
    obtain ⟨U,withinU,mass,near⟩ := QuotientStripCoverLower.rational_bands B ep ((div_le_one kp).mpr scale)
    let short := bins.filter fun i => 4*W*(hi i-lo i)<3
    have shortSub : short⊆bins := filter_subset _ _
    have lengths : (∑ i∈short, (hi i-lo i))≤3*α/4 := by
      have price (i : ι) (im : i∈short) : hi i-lo i≤3/(4*W) := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith only [(mem_filter.mp im).2.le]
      have count : (short.card:ℝ)≤V := (by exact_mod_cast card_le_card shortSub :
        (short.card:ℝ)≤(bins.card:ℝ)).trans visits
      calc _ ≤ ∑ _i∈short,3/(4*W) := sum_le_sum price
           _ = (short.card:ℝ)*(3/(4*W)) := by simp
           _ ≤ V*(3/(4*W)) := mul_le_mul_of_nonneg_right count (by positivity)
           _ = 3*α/4 := by dsimp [W]; field_simp; ring
    have sub : region bins lo hi⊆region short lo hi∪U := by
      intro ρ inc
      obtain ⟨i,im,inside⟩ := by simpa only [region,Set.mem_iUnion,exists_prop] using inc
      by_cases narrow : i∈short
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨narrow,inside⟩⟩)
      · have wide : 3≤4*W*(hi i-lo i) := le_of_not_gt (fun h => narrow (mem_filter.mpr ⟨im,h⟩))
        obtain ⟨bpos,cap,close⟩ := near_rational wp cp scale (valid i im).1 inside.1 inside.2
          (valid i im).2.2 (weights i im) wide (peak i im)
        exact Or.inr (near ρ (contained inc) (a i) (b i) bpos (Nat.le_floor cap) close)
    have fin : volume (region short lo hi∪U)≠⊤ :=
      measure_ne_top_of_subset (Set.union_subset (within short lo hi (fun i im => valid i (shortSub im))) withinU)
        (by simp [Real.volume_Icc])
    have total := (measureReal_mono sub fin).trans (measureReal_union_le _ _)
    have shortLength := (length_le short lo hi (fun i im => (valid i (shortSub im)).2.1)).trans lengths
    have upper := mass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Bmax (by norm_num)) ep)
    change α≤_ at total
    have quarter : α/4≤2*H*ε := by linarith only [total,shortLength,upper]
    have multiplied := mul_le_mul_of_nonneg_right quarter (sq_nonneg K)
    have identity : 2*H*ε*K^2=(2883584/9)*C^2*W^3 := by dsimp [H,ε]; field_simp; ring
    rw [identity] at multiplied
    nlinarith only [multiplied,mul_nonneg (sq_nonneg C) (show 0≤W^3 by positivity)]
  have cleared := mul_le_mul_of_nonneg_right reduced (by positivity : 0≤α^3)
  have id : W^3*α^3=V^3 := by dsimp only [W]; field_simp
  calc K^2*α^4 = (K^2*α)*α^3 := by ring
       _ ≤ (1281593*W^3*C^2)*α^3 := cleared
       _ = 1281593*V^3*C^2 := by linear_combination 1281593*C^2*id

set_option exponentiation.threshold 4096 in
/-- At 2048-bit scale, at most `2^128` visits with at most `2^128−1` live
labels per wide bin reach strictly less than `2⁻³⁴⁶` of the unit ratio interval. -/
theorem full_width {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {N : ℕ} (width : 2^2047≤N) (visits : bins.card≤2^128)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (peak : ∀ i∈bins, 72≤Real.sqrt N*(hi i-lo i) →
      (liveLabels (Real.sqrt N) (lo i) (hi i) (a i) (b i)).card+1≤2^128) :
    volume.real (region bins lo hi)<1/(2:ℝ)^346 := by
  have np : 0<N := (by positivity : 0<(2:ℕ)^2047).trans_le width
  have bound := partial_cover bins lo hi a b (K:=Real.sqrt N) (V:=(2:ℝ)^128) (C:=(2:ℝ)^128)
    (Real.sqrt_pos.mpr (by exact_mod_cast np)) (by norm_num) (by exact_mod_cast visits)
    valid weights (fun i im room => by exact_mod_cast peak i im room)
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at bound
  apply lt_of_not_ge
  intro small
  have npow := pow_le_pow_left₀ (by positivity) small 4
  have low : (2:ℝ)^2047≤N := by exact_mod_cast width
  have impossible := (mul_le_mul low npow (by positivity) (Nat.cast_nonneg N)).trans bound
  norm_num at impossible

end PrimeFactors.QuotientStripPeakCoverage
