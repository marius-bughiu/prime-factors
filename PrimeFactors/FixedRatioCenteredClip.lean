import PrimeFactors.FixedRatioClippedMenu

/-!
# How clipping at either end changes the rank order

On either side of the center 3p/2, individual rank lengths decrease.
Restricting that branch to an interval containing the center can shorten
its terminal shell and remove subsequent shells. This preserves the
ordering on both branches, hence the initial ranks maximize the remaining
continuous partner length. The full-size interior anchors satisfy the
criterion for both published bands.
-/

namespace PrimeFactors.FixedRatioCenteredClip
open FixedRatioClippedMenu (clip right_mono)
open Set Finset MeasureTheory Real FixedRatioMenuLength
open FixedRatioMenuSpacing (increment)
open private PrimeFactors.FixedRatioMenuLength.meas PrimeFactors.FixedRatioMenuLength.take_first
  PrimeFactors.FixedRatioMenuLength.late_width PrimeFactors.FixedRatioMenuLength.cross
  from PrimeFactors.FixedRatioMenuLength
open private PrimeFactors.FixedRatioMenuSpacing.increment_anti from PrimeFactors.FixedRatioMenuSpacing

def right (c : ℝ) (k : ℕ) := shell c k ∩ Set.Ici c
def left (c : ℝ) (k : ℕ) := shell c k \ Set.Ici c

private theorem shell_finite {c : ℝ} (cn : 0≤c) (k : ℕ) : volume (shell c k)≠⊤ :=
  measure_ne_top_of_subset Set.diff_subset
    (PrimeFactors.FixedRatioMenuLength.meas cn (show 0≤(k:ℝ)+1 by positivity)).2

private theorem shell_meas {c : ℝ} (cn : 0≤c) (k : ℕ) : MeasurableSet (shell c k) :=
  (PrimeFactors.FixedRatioMenuLength.meas cn (show 0≤(k:ℝ)+1 by positivity)).1.diff
    (PrimeFactors.FixedRatioMenuLength.meas cn (Nat.cast_nonneg k)).1

private theorem right_cumulative {c t : ℝ} (cn : 0≤c) (tn : 0≤t) :
    sublevel c t ∩ Set.Ici c=Set.Ico c (upper c t) := by
  ext q
  change ((0≤q ∧ excess c q<t) ∧ c≤q) ↔ c≤q ∧ q<upper c t
  have crit (cq : c≤q) : excess c q<t ↔ q<upper c t := by
    have qp := cn.trans cq
    have a := sq_lt_sq₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt cq)) (Real.sqrt_nonneg (t/2))
    have b := sq_lt_sq₀ (Real.sqrt_nonneg q) (add_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg (t/2)))
    rw [Real.sq_sqrt (show 0≤t/2 by positivity)] at a
    rw [Real.sq_sqrt qp] at b
    change (2*(√q-√c)^2<t) ↔ q<(√c+√(t/2))^2
    rw [b]
    constructor
    · intro h; have s := a.mp (by linarith only [h]); linarith only [s]
    · intro h; have s := a.mpr (by linarith only [h]); linarith only [s]
  exact ⟨fun ⟨⟨_,h⟩,cq⟩ => ⟨cq,(crit cq).mp h⟩,
         fun ⟨cq,h⟩ => ⟨⟨cn.trans cq,(crit cq).mpr h⟩,cq⟩⟩

private theorem top_width {c t : ℝ} (cn : 0≤c) (tn : 0≤t) :
    upper c t-c=t/2+√(2*c)*√t := by
  unfold upper
  nlinarith only [Real.sq_sqrt cn,Real.sq_sqrt (show 0≤t/2 by positivity),
    PrimeFactors.FixedRatioMenuLength.cross cn tn]

private theorem right_area {c t : ℝ} (cn : 0≤c) (tn : 0≤t) :
    volume.real (sublevel c t ∩ Set.Ici c)=t/2+√(2*c)*√t := by
  have id := top_width cn tn
  rw [right_cumulative cn tn,Real.volume_real_Ico_of_le (by
    have nn : 0≤t/2+√(2*c)*√t := by positivity
    linarith only [id,nn]),id]

theorem right_width {c : ℝ} (cn : 0≤c) (k : ℕ) :
    volume.real (right c k)=1/2+√(2*c)*increment k := by
  let T (h : ℝ) := sublevel c h ∩ Set.Ici c
  have sub : T k⊆T ((k:ℝ)+1) := fun _ ⟨⟨qp,lt⟩,l⟩ => ⟨⟨qp,lt.trans (lt_add_one _)⟩,l⟩
  have rep : right c k=T ((k:ℝ)+1) \ T k := by
    ext q; simp only [right,shell,T,Set.mem_diff,Set.mem_inter_iff]; tauto
  rw [rep,measureReal_diff sub ((PrimeFactors.FixedRatioMenuLength.meas cn (Nat.cast_nonneg k)).1.inter measurableSet_Ici)
    (measure_ne_top_of_subset Set.inter_subset_left (PrimeFactors.FixedRatioMenuLength.meas cn (show 0≤(k:ℝ)+1 by positivity)).2)]
  simp only [T,right_area cn (Nat.cast_nonneg k),right_area cn (show 0≤(k:ℝ)+1 by positivity),increment]
  ring

private theorem parts {c : ℝ} (cn : 0≤c) (k : ℕ) :
    volume.real (right c k)+volume.real (left c k)=volume.real (shell c k) :=
  measureReal_inter_add_diff measurableSet_Ici (shell_finite cn k)

theorem left_anti (p : ℕ) : Antitone (fun k : ℕ => volume.real (left (3*(p:ℝ)/2) k)) := by
  intro i j ord
  let c := 3*(p:ℝ)/2
  have cn : 0≤c := by dsimp [c]; positivity
  have threshold : 2*c=(3*p:ℕ) := by dsimp [c]; push_cast; ring
  have ai := parts cn i; have aj := parts cn j
  rw [right_width cn] at ai aj
  change volume.real (left c j)≤volume.real (left c i)
  rcases lt_or_ge j (3*p) with small|large
  · have ih : (i:ℝ)+1≤2*c := by rw [threshold]; exact_mod_cast ord.trans_lt small
    have jh : (j:ℝ)+1≤2*c := by rw [threshold]; exact_mod_cast small
    rw [shell_length i ih] at ai
    rw [shell_length j jh] at aj
    have minor := mul_le_mul_of_nonneg_left (PrimeFactors.FixedRatioMenuSpacing.increment_anti ord) (Real.sqrt_nonneg (2*c))
    linarith only [ai,aj,minor]
  · have jl : 2*c≤j := by rw [threshold]; exact_mod_cast large
    rw [PrimeFactors.FixedRatioMenuLength.late_width cn j jl] at aj
    linarith only [aj,show 0≤volume.real (left c i) from ENNReal.toReal_nonneg]

private theorem left_mono {c q t : ℝ} (ct : t≤c) (qt : q≤t) : excess c t≤excess c q := by
  have a := pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt ct))
    (sub_le_sub_left (Real.sqrt_le_sqrt qt) (√c)) 2
  unfold excess
  nlinarith only [a]

/-- If a farther right shell still meets an upper cut, every earlier shell is
entirely before that cut. The same argument applies on the left by reflection. -/
private theorem truncate {A : ℕ→Set ℝ} {C : Set ℝ} (anti : Antitone (fun k => volume.real (A k)))
    (fin : ∀ k, volume (A k)≠⊤) (before : ∀ {i j : ℕ}, i<j → (A j ∩ C).Nonempty → A i⊆C) :
    Antitone (fun k => volume.real (A k ∩ C)) := by
  intro i j ord
  change volume.real (A j ∩ C)≤volume.real (A i ∩ C)
  rcases ord.eq_or_lt with rfl|lt
  · rfl
  · rcases (A j ∩ C).eq_empty_or_nonempty with empty|occupied
    · rw [empty,measureReal_empty]; exact ENNReal.toReal_nonneg
    · rw [Set.inter_eq_left.mpr (before lt occupied)]
      exact (measureReal_mono Set.inter_subset_left (fin j)).trans (anti ord)

theorem centered_order (p : ℕ) {C : Set ℝ} (conn : C.OrdConnected) (center : 3*(p:ℝ)/2∈C) :
    Antitone (fun k : ℕ => volume.real (shell (3*(p:ℝ)/2) k ∩ C)) := by
  let c := 3*(p:ℝ)/2
  have cn : 0≤c := by dsimp [c]; positivity
  have rightOrd : Antitone (fun k => volume.real (right c k)) := by
    intro i j ij
    change volume.real (right c j)≤volume.real (right c i)
    rw [right_width cn,right_width cn]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (PrimeFactors.FixedRatioMenuSpacing.increment_anti ij)
      (Real.sqrt_nonneg _)) _
  have higher {i j : ℕ} (ij : i<j) {x y : ℝ} (xm : x∈shell c i) (ym : y∈shell c j) : excess c x<excess c y :=
    (mem_shell.mp xm).2.2.trans_le ((by exact_mod_cast ij : (i:ℝ)+1≤j).trans (mem_shell.mp ym).2.1)
  have R := truncate (C:=C) rightOrd (fun k => measure_ne_top_of_subset Set.inter_subset_left (shell_finite cn k)) (by
    rintro i j ij ⟨y,⟨ym,cy⟩,yh⟩ x ⟨xm,cx⟩
    refine conn.out center yh ⟨cx,le_of_not_gt (fun bad => ?_)⟩
    exact (not_le_of_gt (higher ij xm ym)) (right_mono cy bad.le))
  have L := truncate (C:=C) (left_anti p) (fun k => measure_ne_top_of_subset Set.diff_subset (shell_finite cn k)) (by
    rintro i j ij ⟨y,⟨ym,cy⟩,yh⟩ x ⟨xm,cx⟩
    have yc : y<c := lt_of_not_ge cy
    have xc : x<c := lt_of_not_ge cx
    refine conn.out yh center ⟨le_of_not_gt (fun bad => ?_),xc.le⟩
    exact (not_le_of_gt (higher ij xm ym)) (left_mono yc.le bad.le))
  have split (k : ℕ) : volume.real (right c k ∩ C)+volume.real (left c k ∩ C)=volume.real (shell c k ∩ C) := by
    have a := measureReal_inter_add_diff (μ:=volume) (s:=shell c k ∩ C) (t:=Set.Ici c)
      measurableSet_Ici (measure_ne_top_of_subset Set.inter_subset_left (shell_finite cn k))
    have r : right c k ∩ C=(shell c k ∩ C) ∩ Ici c := by
      ext q; simp only [right,Set.mem_inter_iff]; tauto
    have l : left c k ∩ C=(shell c k ∩ C) \ Ici c := by
      ext q; simp only [left,Set.mem_inter_iff,Set.mem_diff]; tauto
    rw [r,l]; exact a
  intro i j ij
  exact (split j).symm.trans_le ((add_le_add (R ij) (L ij)).trans_eq (split i))

theorem centered_optimal (p : ℕ) {C : Set ℝ} (conn : C.OrdConnected) (center : 3*(p:ℝ)/2∈C) (S : Finset ℕ) :
    volume.real ((⋃k∈S,shell (3*(p:ℝ)/2) k) ∩ C) ≤
    volume.real ((⋃k∈Finset.range S.card,shell (3*(p:ℝ)/2) k) ∩ C) := by
  let c := 3*(p:ℝ)/2
  have cn : 0≤c := by dsimp [c]; positivity
  have sum (V : Finset ℕ) :
      volume.real ((⋃k∈V,shell c k) ∩ C) = ∑k∈V,volume.real (shell c k ∩ C) := by
    rw [Set.iUnion₂_inter]
    exact measureReal_biUnion_finset (fun _ _ _ _ ne => (shell_disjoint c ne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun k _ => (shell_meas cn k).inter conn.measurableSet)
      (fun k _ => measure_ne_top_of_subset Set.inter_subset_left (shell_finite cn k))
  rw [sum,sum]
  exact PrimeFactors.FixedRatioMenuLength.take_first _ _ (centered_order p conn center)

/-- The interior anchor range leaves room for the entire ratio interval
for every radius up to 1/32, including both published fixed radii. -/
theorem full_band {u p r : ℝ} (up : 0<u) (pl : 79*u/128≤p) (ph : p≤82*u/128)
    (cap : r≤1/32) :
    clip (u/2) p r=Set.Icc ((3/2-r)*p) ((3/2+r)*p) := by
  have pos : 0<p := by linarith only [pl,up]
  ext q
  constructor
  · intro m; exact m.2.2.2.2.2.2
  · rintro ⟨ql,qh⟩
    have lowS : 47/32≤3/2-r := by linarith only [cap]
    have highS : 3/2+r≤49/32 := by linarith only [cap]
    have low := (mul_le_mul_of_nonneg_right lowS pos.le).trans ql
    have high := qh.trans (mul_le_mul_of_nonneg_right highS pos.le)
    have qmin : 7*u/8≤q := by linarith only [low,pl,up]
    have xy := mul_le_mul pl qmin (by positivity) (by positivity)
    refine ⟨by linarith only [up,pl],by linarith only [up,ph],by linarith only [up,qmin],
      by linarith only [high,ph,up],by linarith only [low,pos],?_,ql,qh⟩
    nlinarith only [xy,sq_nonneg u]

open InteriorBatchPopulation (U)
open private interior_bounds from PrimeFactors.MeanSquarePrimePartners
set_option exponentiation.threshold 4096 in
theorem interior_domains {p : ℕ} (pm : p∈InteriorBatchPopulation.interior) {w : ℕ} (wide : w≤15) :
    let r := QuotientStripFixedRationalPrimeBand.radius w
    clip ((U:ℝ)/2) p r=Set.Icc ((3/2-r)*(p:ℝ)) ((3/2+r)*(p:ℝ)) := by
  obtain ⟨pl,ph,_⟩ := interior_bounds pm
  apply full_band (by norm_num [U])
  · have h : ((79*(U/128):ℕ):ℝ)≤p := by exact_mod_cast pl
    exact (by norm_num [U] : 79*(U:ℝ)/128=((79*(U/128):ℕ):ℝ)).trans_le h
  · have h : (p:ℝ)≤((82*(U/128):ℕ):ℝ) := by exact_mod_cast ph
    exact h.trans_eq (by norm_num [U])
  · have h : (w:ℝ)≤15 := by exact_mod_cast wide
    unfold QuotientStripFixedRationalPrimeBand.radius
    linarith only [h]

theorem interior_optimal {p : ℕ} (pm : p∈InteriorBatchPopulation.interior)
    {w : ℕ} (wide : w≤15) (S : Finset ℕ) :
    let c := 3*(p:ℝ)/2
    let C := clip ((U:ℝ)/2) p (QuotientStripFixedRationalPrimeBand.radius w)
    volume.real ((⋃k∈S,shell c k) ∩ C) ≤ volume.real ((⋃k∈Finset.range S.card,shell c k) ∩ C) := by
  dsimp only
  rw [interior_domains pm wide]
  have rp : 0≤QuotientStripFixedRationalPrimeBand.radius w*(p:ℝ) := by
    unfold QuotientStripFixedRationalPrimeBand.radius
    positivity
  apply centered_optimal p (C:=Set.Icc _ _) inferInstance _ S
  exact ⟨by linarith only [rp],by linarith only [rp]⟩

/-- On a positive anchor of the given bit width, the center belongs to
the exact eligible ratio slice precisely between the product-size and
partner-width boundaries. -/
theorem center_allowed {x p r : ℝ} (xp : 0<x) (pl : x≤p) (ph : p<2*x) (rn : 0≤r) :
    3*p/2∈clip x p r ↔ 4*x^2≤3*p^2 ∧ 3*p<4*x := by
  have pos := xp.trans_le pl
  have rp := mul_nonneg rn pos.le
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨_,_,_,qh,_,prod,_,_⟩; exact ⟨by nlinarith only [prod],by linarith only [qh]⟩
  · rintro ⟨prod,qh⟩
    exact ⟨pl,ph,by linarith only [pl,pos],by linarith only [qh],by linarith only [pos],
      by nlinarith only [prod],by linarith only [rp],by linarith only [rp]⟩

private theorem clip_connected {x p r : ℝ} (pn : 0≤p) : (clip x p r).OrdConnected := by
  constructor
  intro a am b bm q qm
  obtain ⟨pl,ph,al,_,ap,prod,alo,_⟩ := am
  obtain ⟨_,_,_,bh,_,_,_,bhi⟩ := bm
  exact ⟨pl,ph,al.trans qm.1,qm.2.trans_lt bh,ap.trans_le qm.1,
    prod.trans (mul_le_mul_of_nonneg_left qm.1 pn),alo.trans qm.1,qm.2.trans bhi⟩

theorem actual_optimal {x r : ℝ} {p : ℕ} (xp : 0<x) (pl : x≤p) (ph : (p:ℝ)<2*x)
    (rn : 0≤r) (full : 4*x^2≤3*(p:ℝ)^2) (width : 3*(p:ℝ)<4*x) (S : Finset ℕ) :
    let c := 3*(p:ℝ)/2
    let C := clip x p r
    volume.real ((⋃k∈S,shell c k) ∩ C) ≤ volume.real ((⋃k∈Finset.range S.card,shell c k) ∩ C) :=
  centered_optimal p (clip_connected (Nat.cast_nonneg _)) ((center_allowed xp pl ph rn).mpr ⟨full,width⟩) S

end PrimeFactors.FixedRatioCenteredClip
