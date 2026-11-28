import PrimeFactors.FixedRatioCenteredClip

/-!
# More primes in the shorter of two clipped rank intervals

Keep 7-bit ordered primes, a full 14-bit product, and the lower half
[5/4,3/2] of the symmetric 3:2 band of radius 1/4. Scanning 7-bit prime
anchors in increasing order for a center-retained reversal gives p=83.
The real slice includes its stationary center 249/2. The first rank
occupies greater real length but the second contains more prime partners.
-/
namespace PrimeFactors.FixedRatioClippedPrimeExample
open Set Finset MeasureTheory Real
open FixedRatioClippedMenu (clip)
open FixedRatioMenuLength (shell excess mem_shell excess_id)
open QuotientStripFixedRationalPrimeBand (radius)
open FixedRatioBandRanks (position bottom)
open private PrimeFactors.FixedRatioCenteredClip.left_mono from PrimeFactors.FixedRatioCenteredClip
open private PrimeFactors.FixedRatioBandRanks.first_integer from PrimeFactors.FixedRatioBandRanks
set_option exponentiation.threshold 2048

noncomputable def region : Set ℝ := clip 64 83 (1/4) ∩ Set.Iic (3*83/2)

theorem region_eq : region=Set.Icc (415/4) (249/2) := by
  ext q
  change ((_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ q≤3*83/2) ↔ (_≤q ∧ q≤_)
  norm_num
  intro b
  constructor
  · rintro ⟨_,_,_,_,a,_⟩; exact a
  · intro a
    exact ⟨by linarith only [a],by linarith only [b],by linarith only [a],
      by linarith only [a],a,by linarith only [b]⟩

private theorem first_above {q : ℝ} (low : 111≤q) (high : q≤3*83/2) :
    q∈shell (3*83/2) 0 := by
  have left := PrimeFactors.FixedRatioCenteredClip.left_mono high low
  have cap : excess (3*83/2) 111<1 := by
    rw [←excess_id (by norm_num) (by norm_num)]
    have sq : 3*(83:ℝ)+2*111-1<√(24*83*111) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith only [sq]
  exact mem_shell.mpr ⟨by linarith only [low],by rw [Nat.cast_zero]; unfold excess; positivity,by simpa using left.trans_lt cap⟩

/-- The first rank contains the full real interval [111,124] of length 13.
The second rank lies in [415/4,111] of length 29/4. -/
theorem real_lengths :
    13≤volume.real (region ∩ shell (3*83/2) 0) ∧
    volume.real (region ∩ shell (3*83/2) 1)≤29/4 := by
  rw [region_eq]
  have lower : Set.Icc (111:ℝ) 124⊆Set.Icc (415/4) (249/2) ∩ shell (3*83/2) 0 := by
    intro q ⟨a,b⟩
    exact ⟨⟨(by norm_num : (415/4:ℝ)≤111).trans a,b.trans (by norm_num)⟩,first_above a (b.trans (by norm_num))⟩
  have upper : Set.Icc (415/4) (249/2) ∩ shell (3*83/2) 1 ⊆ Set.Icc (415/4) 111 := by
    rintro q ⟨⟨a,b⟩,qm⟩
    refine ⟨a,le_of_not_gt (fun h => ?_)⟩
    have first := first_above h.le (by linarith only [b])
    exact Set.disjoint_left.mp (FixedRatioMenuLength.shell_disjoint _ (by decide : (0:ℕ)≠1)) first qm
  have lo := measureReal_mono (μ:=volume) lower
    (measure_ne_top_of_subset Set.inter_subset_left (measure_Icc_lt_top.ne))
  have hi := measureReal_mono (μ:=volume) upper (measure_Icc_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (by norm_num)] at lo hi
  exact ⟨by linarith only [lo],by linarith only [hi]⟩

theorem census {q : ℕ} : (q:ℝ)∈region ∧ q.Prime ↔ q=107 ∨ q=109 ∨ q=113 := by
  rw [region_eq]
  have grid : (q:ℝ)∈Set.Icc (415/4) (249/2) ↔ 104≤q ∧ q≤124 := by
    change (_≤(q:ℝ) ∧ (q:ℝ)≤_) ↔ _
    rw [div_le_iff₀ (by norm_num),le_div_iff₀ (by norm_num)]
    constructor
    · rintro ⟨l,h⟩
      have a : 415≤q*4 := by exact_mod_cast l
      have b : q*2≤249 := by exact_mod_cast h
      omega
    · rintro ⟨l,h⟩
      exact ⟨by exact_mod_cast (show 415≤q*4 by omega),by exact_mod_cast (show q*2≤249 by omega)⟩
  rw [grid]
  have all : ∀ n∈Finset.Icc 104 124, Nat.Prime n ↔ n=107 ∨ n=109 ∨ n=113 := by decide +kernel
  exact ⟨fun ⟨m,z⟩ => (all q (Finset.mem_Icc.mpr m)).mp z,by rintro (rfl|rfl|rfl) <;> norm_num⟩

abbrev widthCode : ℕ := 2^503

private theorem certify {q v k : ℕ} (size : 576≤83*q) (vp : 0<v)
    (before : (v-1)^2<24*(83*q)) (after : 24*(83*q)≤v^2) (idx : 249+2*q+1=v+k) :
    position 83 q widthCode=k := by
  have sizeR : (24:ℝ)≤√(83*q:ℕ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast size)
  have width : radius widthCode=(1:ℝ)/4 := by norm_num [radius,widthCode]
  have room : 6≤√(83*q:ℕ)*(1/4:ℝ) := by linarith only [sizeR]
  rw [position,width,bottom (by omega : 0<83*q) (by norm_num) (by norm_num) room,
    PrimeFactors.FixedRatioBandRanks.first_integer vp before after]
  have ic : ((3*83+2*q:ℕ):ℤ)+1=v+k := by exact_mod_cast idx
  omega

theorem ranks : position 83 107 widthCode=2 ∧ position 83 109 widthCode=2 ∧ position 83 113 widthCode=1 := by
  exact ⟨certify (v:=462) (by decide) (by decide) (by decide) (by decide) (by decide),
    certify (v:=466) (by decide) (by decide) (by decide) (by decide) (by decide),
    certify (v:=475) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem prime_products : Nat.Prime 83 ∧ 83*107=8881 ∧ 83*109=9047 ∧ 83*113=9379 := by norm_num

/-- An exact description of the eligible primes at each of the two ranks. -/
theorem prime_ranks {q : ℕ} :
    ((q:ℝ)∈region ∧ q.Prime ∧ position 83 q widthCode=1 ↔ q=113) ∧
    ((q:ℝ)∈region ∧ q.Prime ∧ position 83 q widthCode=2 ↔ q=107 ∨ q=109) := by
  obtain ⟨a,b,c⟩ := ranks
  constructor
  · constructor
    · rintro ⟨reg,pr,h⟩
      rcases census.mp ⟨reg,pr⟩ with rfl|rfl|rfl <;> omega
    · rintro rfl
      obtain ⟨reg,pr⟩ := census.mpr (Or.inr (Or.inr rfl))
      exact ⟨reg,pr,c⟩
  · constructor
    · rintro ⟨reg,pr,h⟩
      rcases census.mp ⟨reg,pr⟩ with rfl|rfl|rfl <;> omega
    · intro m
      obtain ⟨reg,pr⟩ := census.mpr (m.elim Or.inl (fun eq => Or.inr (Or.inl eq)))
      exact ⟨reg,pr,m.elim (fun eq => eq ▸ a) (fun eq => eq ▸ b)⟩

end PrimeFactors.FixedRatioClippedPrimeExample
