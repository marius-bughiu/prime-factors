import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PrimeFactors.QuotientStripCoverBudget

/-!
# Cost of covering every ratio with integer-weighted traces

The charge counts each interval visit and its enclosed integer trace labels
before further screening. The intervals may overlap and use different weights.
-/

namespace PrimeFactors.QuotientStripCoverLower
open MeasureTheory Finset Set
open scoped BigOperators

/-- In the j-th of b equal subintervals, keep a band at each endpoint. -/
private noncomputable def tile (ε : ℝ) (b j : ℕ) : Set ℝ :=
  Set.Icc 1 2 ∩
    (Set.Icc (((b:ℝ)+j)/b) (((b:ℝ)+j+ε)/b) ∪
     Set.Icc (((b:ℝ)+j+1-ε)/b) (((b:ℝ)+j+1)/b))

private theorem tile_length {ε : ℝ} (ep : 0≤ε) {b : ℕ} (bp : 0<b) (j : ℕ) :
    volume.real (tile ε b j)≤2*ε/b := by
  have pos : (0:ℝ)<b := by exact_mod_cast bp
  let A := Set.Icc (((b:ℝ)+j)/b) (((b:ℝ)+j+ε)/b)
  let D := Set.Icc (((b:ℝ)+j+1-ε)/b) (((b:ℝ)+j+1)/b)
  have finite : volume (A∪D)≠⊤ := by
    apply measure_union_ne_top <;> simp [A,D,Real.volume_Icc]
  have below : tile ε b j⊆A∪D := inter_subset_right
  calc
    _ ≤ volume.real (A∪D) := measureReal_mono below finite
    _ ≤ volume.real A+volume.real D := measureReal_union_le _ _
    _ = _ := by
      dsimp [A,D]
      rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) pos.le),
        Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) pos.le)]
      ring

private theorem near_tile {ρ ε : ℝ} (inside : ρ∈Set.Icc 1 2) (tiny : ε≤1)
    {a b : ℕ} (bp : 0<b) (near : |(a:ℝ)-b*ρ|<ε) :
    ∃ j∈Finset.range b, ρ∈tile ε b j := by
  have pos : (0:ℝ)<b := by exact_mod_cast bp
  have xmin : (b:ℝ)≤b*ρ := by simpa using mul_le_mul_of_nonneg_left inside.1 pos.le
  have xmax : (b:ℝ)*ρ≤2*b := by simpa [mul_comm] using mul_le_mul_of_nonneg_left inside.2 pos.le
  obtain ⟨ml,mh⟩ := abs_lt.mp near
  have lower : (b:ℝ)<a+1 := by linarith only [xmin,tiny,ml]
  have upper : (a:ℝ)<2*b+1 := by linarith only [xmax,tiny,mh]
  have l : b<a+1 := by exact_mod_cast lower
  have h : a<2*b+1 := by exact_mod_cast upper
  have left (ba : b<a) (below : (b:ℝ)*ρ≤a) : ∃ j∈Finset.range b, ρ∈tile ε b j := by
    let j := a-b-1
    have eq : (b:ℝ)+j+1=a := by exact_mod_cast (show b+j+1=a by dsimp [j]; omega)
    refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),inside,Or.inr ?_⟩
    change ρ∈Set.Icc (((b:ℝ)+j+1-ε)/b) (((b:ℝ)+j+1)/b)
    rw [eq]
    exact ⟨(div_le_iff₀ pos).2 (by nlinarith only [mh]),(le_div_iff₀ pos).2 (by nlinarith only [below])⟩
  by_cases top : a=2*b
  · apply left (by omega)
    simpa only [top,Nat.cast_mul,Nat.cast_ofNat] using xmax
  by_cases after : (a:ℝ)≤b*ρ
  · let j := a-b
    have eq : (b:ℝ)+j=a := by exact_mod_cast (show b+j=a by dsimp [j]; omega)
    refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),inside,Or.inl ?_⟩
    change ρ∈Set.Icc (((b:ℝ)+j)/b) (((b:ℝ)+j+ε)/b)
    rw [eq]
    exact ⟨(div_le_iff₀ pos).2 (by nlinarith only [after]),(le_div_iff₀ pos).2 (by nlinarith only [ml])⟩
  · have ba : (b:ℝ)<a := xmin.trans_lt (lt_of_not_ge after)
    exact left (by exact_mod_cast ba) (le_of_not_ge after)

/-- The complete set of rationals with bounded denominators and tolerance
|a−bρ|<ε in [1,2] is contained in a set of length at most 2 B ε. -/
theorem rational_bands (B : ℕ) {ε : ℝ} (ep : 0≤ε) (tiny : ε≤1) :
    ∃ U : Set ℝ, U⊆Set.Icc 1 2 ∧ volume.real U≤2*B*ε ∧
      ∀ ρ∈Set.Icc (1:ℝ) 2, ∀ a b : ℕ, 0<b → b≤B → |(a:ℝ)-b*ρ|<ε → ρ∈U := by
  let row (b : ℕ) := ⋃ j∈Finset.range b, tile ε b j
  let U := ⋃ b∈Finset.Icc 1 B, row b
  refine ⟨U,?_,?_,?_⟩
  · intro ρ hp
    obtain ⟨b,_,j,_,pt⟩ := by
      simpa only [U,row,Set.mem_iUnion,exists_prop] using hp
    exact pt.1
  · have one (b : ℕ) (bp : 0<b) : volume.real (row b)≤2*ε := by
      have pos : (0:ℝ)<b := by exact_mod_cast bp
      calc
        _ ≤ ∑ j∈Finset.range b, volume.real (tile ε b j) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j∈Finset.range b, 2*ε/b := Finset.sum_le_sum (fun j _ => tile_length ep bp j)
        _ = _ := by simp; field_simp
    calc
      _ ≤ ∑ b∈Finset.Icc 1 B, volume.real (row b) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _b∈Finset.Icc 1 B, 2*ε := Finset.sum_le_sum (fun _ hm => one _ (Finset.mem_Icc.mp hm).1)
      _ = _ := by simp [Nat.card_Icc]; ring
  · intro ρ hρ a b bp cap near
    obtain ⟨j,hj,hit⟩ := near_tile hρ tiny bp near
    exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨bp,cap⟩,
      Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hit⟩⟩⟩⟩

/-- If intervals together with another subset cover the unit-length ratio range,
the sum of their lengths plus the measure of that subset is at least one. -/
theorem total_length {ι : Type*} (s : Finset ι) (lo hi : ι→ℝ) {U : Set ℝ}
    (valid : ∀ i∈s, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2) (within : U⊆Set.Icc 1 2)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, (∃ i∈s, ρ∈Set.Icc (lo i) (hi i)) ∨ ρ∈U) :
    1≤(∑ i∈s, (hi i-lo i))+volume.real U := by
  let V := ⋃ i∈s, Set.Icc (lo i) (hi i)
  have eq : Set.Icc 1 2=V∪U := by
    ext ρ
    constructor
    · intro h
      rcases covers ρ h with ⟨i,hm,hr⟩|hu
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hm,hr⟩⟩)
      · exact Or.inr hu
    · rintro (hv|hu)
      · obtain ⟨i,hi',ht⟩ := by simpa only [V,Set.mem_iUnion,exists_prop] using hv
        exact ⟨(valid i hi').1.trans ht.1,ht.2.trans (valid i hi').2.2⟩
      · exact within hu
  have sum : volume.real V≤∑ i∈s, (hi i-lo i) := by
    apply (measureReal_biUnion_finset_le s _).trans
    exact Finset.sum_le_sum (fun i hm => (Real.volume_real_Icc_of_le (valid i hm).2.1).le)
  calc
    (1:ℝ) = volume.real (Set.Icc (1:ℝ) 2) := by norm_num [Real.volume_real_Icc]
    _ = volume.real (V∪U) := congrArg _ eq
    _ ≤ volume.real V+volume.real U := measureReal_union_le _ _
    _ ≤ _ := add_le_add_right sum _

/-- Any finite family covering all real ratios in [1,2] pays this charge.
A bin is charged at least one visit. Its labels need only be charged when
K times its width is at least 72. -/
theorem cost_lower {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b cost : ι→ℕ)
    {K : ℝ} (kp : 0<K)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (visit : ∀ i∈bins, 0<cost i)
    (charged : ∀ i∈bins, 72≤K*(hi i-lo i) →
      QuotientStripCoverBudget.labels K (lo i) (hi i) (a i) (b i)<cost i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    K^2≤1281593*((bins.sum cost:ℕ):ℝ)^3 := by
  classical
  let T : ℝ := (bins.sum cost:ℕ)
  let S := 2*T/3
  have sumCost : (∑ i∈bins, (cost i:ℝ))=T := by simp [T,Nat.cast_sum]
  obtain ⟨i0,hm,_⟩ := covers 1 (by norm_num)
  have tone : 1≤T := by
    have base : cost i0≤bins.sum cost := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    change (1:ℝ)≤((bins.sum cost:ℕ):ℝ)
    exact_mod_cast (show 1≤bins.sum cost from (visit i0 hm).trans_le base)
  have sp : 0<S := by dsimp [S]; linarith only [tone]
  have tc : T^2≤T^3 := by nlinarith only [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr tone)]
  change K^2≤1281593*T^3
  by_cases small : K<528*S
  · have sq := pow_le_pow_left₀ kp.le small.le 2
    dsimp only [S] at sq
    nlinarith only [sq,tc,sq_nonneg T]
  have large : 528*S≤K := le_of_not_gt small
  have scale : 144*S≤K := by linarith only [large,sp]
  let ε := 528*S/K
  let B := ⌊1024*S^2/K⌋₊
  have en : 0≤ε := by dsimp [ε]; positivity
  have tiny : ε≤1 := (div_le_one kp).mpr large
  have Bmax : (B:ℝ)≤1024*S^2/K := Nat.floor_le (by positivity)
  obtain ⟨U,within,mass,nearby⟩ := rational_bands B en tiny
  let short := bins.filter fun i => 2*S*(hi i-lo i)<cost i
  have sub : short⊆bins := Finset.filter_subset _ _
  have lengths : (∑ i∈short, (hi i-lo i))≤3/4 := by
    have compare : ∀ i∈short, hi i-lo i≤(cost i:ℝ)/(2*S) := by
      intro i inc
      apply (le_div_iff₀ (by positivity : 0<2*S)).2
      nlinarith only [(Finset.mem_filter.mp inc).2.le]
    have sumSmall : (∑ i∈short, (cost i:ℝ))≤T := sumCost ▸
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i∈short, (cost i:ℝ)/(2*S) := Finset.sum_le_sum compare
      _ = (∑ i∈short, (cost i:ℝ))/(2*S) := (Finset.sum_div ..).symm
      _ ≤ T/(2*S) := div_le_div_of_nonneg_right sumSmall (by positivity)
      _ = 3/4 := by dsimp only [S]; field_simp; ring
  have total := total_length short lo hi (fun i im => valid i (sub im)) within (by
    intro ρ inRange
    obtain ⟨i,im,hr⟩ := covers ρ inRange
    by_cases sm : i∈short
    · exact Or.inl ⟨i,sm,hr⟩
    · apply Or.inr
      have budget : (cost i:ℝ)≤2*S*(hi i-lo i) := by
        exact le_of_not_gt (fun hlt => sm (Finset.mem_filter.mpr ⟨im,hlt⟩))
      have width := sub_nonneg.mpr (valid i im).2.1
      have one : (1:ℝ)≤cost i := by exact_mod_cast visit i im
      have room : 72≤K*(hi i-lo i) := by
        nlinarith only [one,budget,mul_le_mul_of_nonneg_right scale width]
      have charge : QuotientStripCoverBudget.labels K (lo i) (hi i) (a i) (b i)+1≤cost i :=
        charged i im room
      have costed : (QuotientStripCoverBudget.labels K (lo i) (hi i) (a i) (b i):ℝ)+1≤cost i :=
        by exact_mod_cast charge
      obtain ⟨bp,cap,approx⟩ := QuotientStripCoverBudget.efficient sp scale
        (valid i im).1 hr.1 hr.2 (valid i im).2.2 (weights i im) (costed.trans budget)
      exact nearby ρ inRange (a i) (b i) bp (Nat.le_floor ((le_div_iff₀ kp).mpr cap.le))
        ((lt_div_iff₀ kp).mpr (by nlinarith only [approx])))
  have band : volume.real U≤2*(1024*S^2/K)*ε := mass.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Bmax (by norm_num)) en)
  have quarter : 1/4≤2*(1024*S^2/K)*ε := by linarith only [total,lengths,band]
  have rearrange := mul_le_mul_of_nonneg_right quarter (sq_nonneg K)
  have ident : 2*(1024*S^2/K)*ε*K^2=1081344*S^3 := by
    dsimp only [ε]
    field_simp
    ring
  rw [ident] at rearrange
  dsimp only [S] at rearrange
  nlinarith only [rearrange,show 0≤T^3 by positivity]

set_option exponentiation.threshold 4096 in
/-- At full size, the visit and label charge strictly exceeds 2⁶⁷⁵ for
any such full cover, whether or not the product is a semiprime. -/
theorem full_width {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b cost : ι→ℕ)
    {N : ℕ} (width : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i) (visit : ∀ i∈bins, 0<cost i)
    (charged : ∀ i∈bins, 72≤Real.sqrt N*(hi i-lo i) →
      QuotientStripCoverBudget.labels (Real.sqrt N) (lo i) (hi i) (a i) (b i)<cost i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^675<bins.sum cost := by
  have np : 0<N := (by norm_num : 0<2^2047).trans_le width
  have budget := cost_lower bins lo hi a b cost (Real.sqrt_pos.mpr (by exact_mod_cast np))
    valid weights visit charged covers
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at budget
  have ncost : N≤1281593*(bins.sum cost)^3 := by exact_mod_cast budget
  by_contra! small
  have smallCube := Nat.pow_le_pow_left small 3
  exact (by decide +kernel : ¬ (2:ℕ)^2047≤1281593*(2^675)^3)
    ((width.trans ncost).trans (Nat.mul_le_mul_left _ smallCube))

end PrimeFactors.QuotientStripCoverLower
