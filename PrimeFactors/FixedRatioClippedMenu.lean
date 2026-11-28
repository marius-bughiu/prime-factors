import PrimeFactors.FixedRatioMenuLength
import PrimeFactors.FixedRatioPrefixExample

/-!
# Rank six on a complete partner interval

A full product-width cutoff can remove every point near the stationary
3:2 ratio. On the 13-bit anchor 4637, the whole surviving interval for the
classroom radius 1/16 lies at rank six. Both of its prime partners attain
that rank. Starting at 10-bit anchors, the search examined increasing bit
widths and primes. It selected the first prime-containing partner interval
above the center that lay wholly in one later rank.
-/
namespace PrimeFactors.FixedRatioClippedMenu
open Set Finset MeasureTheory Real FixedRatioMenuLength
set_option maxRecDepth 4096

/-- With X=2^(b−1), impose b bits for both factors, ordered factors,
a full 2b-bit product and the given 3:2 ratio interval. -/
def clip (X p r : ℝ) := {q : ℝ | X≤p ∧ p<2*X ∧ X≤q ∧ q<2*X ∧ p<q ∧
    2*X^2≤p*q ∧ (3/2-r)*p≤q ∧ q≤(3/2+r)*p}

theorem right_mono {c q t : ℝ} (center : c≤q) (inc : q≤t) :
    excess c q≤excess c t := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt center))
  exact sub_le_sub_right (Real.sqrt_le_sqrt inc) _

/-- If clipping retains the full first B ranks, then they remain optimal
under clipping, with any competing B ranks and natural anchor p. -/
theorem intact (p : ℕ) (S : Finset ℕ) (C : Set ℝ)
    (kept : sublevel (3*(p:ℝ)/2) S.card⊆C) :
    volume.real (C ∩ (⋃ k∈S,shell (3*(p:ℝ)/2) k))≤
    volume.real (C ∩ (⋃ k∈Finset.range S.card,shell (3*(p:ℝ)/2) k)) := by
  have c : 0≤3*(p:ℝ)/2 := by positivity
  have finite (t : ℝ) (tp : 0≤t) : volume (sublevel (3*(p:ℝ)/2) t)≠⊤ := by
    rcases le_or_gt t (2*(3*(p:ℝ)/2)) with a|a
    · rw [sublevel_before tp a]; simp [Real.volume_Ioo]
    · rw [sublevel_after c a]; simp [Real.volume_Ico]
  have bounded : (⋃ k∈S,shell (3*(p:ℝ)/2) k)⊆sublevel (3*(p:ℝ)/2) (((S.sup id:ℕ):ℝ)+1) := by
    intro q m
    obtain ⟨k,km,qm⟩ := Set.mem_iUnion₂.mp m
    obtain ⟨qp,_,hi⟩ := mem_shell.mp qm
    have cap : (k:ℝ)≤(S.sup id:ℕ) := by exact_mod_cast (Finset.le_sup (f:=id) km)
    exact ⟨qp,hi.trans_le (by linarith only [cap])⟩
  have le := measureReal_mono (Set.inter_subset_right (s:=C) (t:=⋃ k∈S,shell (3*(p:ℝ)/2) k))
    (measure_ne_top_of_subset bounded (finite _ (by positivity)))
  rw [initial_region,Set.inter_eq_right.mpr kept]
  exact le.trans ((optimal p S).trans_eq (congrArg _ (initial_region _ _)))

theorem slice : clip 4096 4637 (1/16)=Set.Icc (33554432/4637) (115925/16) := by
  ext q
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_≤q ∧ q≤_)
  norm_num
  constructor
  · rintro ⟨a,b,c,d,e,f⟩; constructor <;> linarith only [a,b,c,d,e,f]
  · rintro ⟨a,b⟩
    exact ⟨by linarith only [a],by linarith only [b],by linarith only [a],by linarith only [a],by linarith only [a],b⟩

private theorem at_left :
    5≤excess (3*4637/2) (33554432/4637) := by
  rw [←excess_id (by norm_num) (by norm_num)]
  have r : √(24*(4637:ℝ)*(33554432/4637))≤3*4637+2*(33554432/4637)-5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [r]

private theorem at_right :
    excess (3*4637/2) (115925/16)<6 := by
  rw [←excess_id (by norm_num) (by norm_num)]
  have r : 3*(4637:ℝ)+2*(115925/16)-6<√(24*4637*(115925/16)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [r]

theorem only_sixth : clip 4096 4637 (1/16)⊆shell (3*4637/2) 5 := by
  intro q qm
  rw [slice] at qm
  have a : 3*(4637:ℝ)/2≤33554432/4637 := by norm_num
  have left := right_mono a qm.1
  have right := right_mono (a.trans qm.1) qm.2
  exact mem_shell.mpr ⟨(by norm_num : (0:ℝ)≤33554432/4637).trans qm.1,
    at_left.trans left,(right.trans_lt at_right).trans_eq (by norm_num)⟩

theorem counterexample :
    volume.real (clip 4096 4637 (1/16) ∩ shell (3*4637/2) 0)=0 ∧
    volume.real (clip 4096 4637 (1/16) ∩ shell (3*4637/2) 5)=673313/74192 := by
  have empty : clip 4096 4637 (1/16) ∩ shell (3*4637/2) 0=∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro q m
    exact Set.disjoint_left.mp (shell_disjoint _ (by decide : (0:ℕ)≠5)) m.2 (only_sixth m.1)
  rw [empty,Set.inter_eq_left.mpr only_sixth,slice,Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem partner_census {q : ℕ} :
    (q:ℝ)∈clip 4096 4637 (1/16) ∧ q.Prime ↔ q=7237 ∨ q=7243 := by
  rw [slice]
  have grid : (q:ℝ)∈Set.Icc (33554432/4637) (115925/16) ↔ 7237≤q ∧ q≤7245 := by
    change (_≤(q:ℝ) ∧ (q:ℝ)≤_) ↔ _
    rw [div_le_iff₀ (by norm_num),le_div_iff₀ (by norm_num)]
    constructor
    · rintro ⟨l,h⟩
      have a : 33554432≤q*4637 := by exact_mod_cast l
      have b : q*16≤115925 := by exact_mod_cast h
      omega
    · rintro ⟨l,h⟩
      exact ⟨by exact_mod_cast (show 33554432≤q*4637 by omega),by exact_mod_cast (show q*16≤115925 by omega)⟩
  rw [grid]
  have check (n : ℕ) (h : n∈Finset.Icc 7237 7245) : Nat.Prime n ↔ n=7237 ∨ n=7243 := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    interval_cases n <;> norm_num
  constructor
  · rintro ⟨m,prime⟩; exact (check _ (Finset.mem_Icc.mpr m)).mp prime
  · rintro (rfl|rfl) <;> norm_num

theorem primes_and_products : Nat.Prime 4637 ∧ 4637*7237=33557969 ∧ 4637*7243=33585791 := by norm_num

theorem ranked_partners {q : ℕ} (ascending : q=7237 ∨ q=7243) :
    FixedRatioBandRanks.position 4637 q FixedRatioPrefixExample.widthCode=6 := by
  obtain ⟨mem,_⟩ := partner_census.mpr ascending
  have size : 9216≤4637*q := by rcases ascending with rfl|rfl <;> decide
  have scale : (96:ℝ)≤Real.sqrt (4637*q:ℕ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast size)
  have room : 6≤Real.sqrt (4637*q:ℕ)*QuotientStripFixedRationalPrimeBand.radius FixedRatioPrefixExample.widthCode := by
    rw [FixedRatioPrefixExample.classroom_radius]; linarith only [scale]
  have correct := (rank_iff (p:=4637) (k:=5) (by omega : 0<4637*q)
    (by rw [FixedRatioPrefixExample.classroom_radius]; norm_num) room).mpr (only_sixth mem)
  exact correct.trans (by norm_num)

end PrimeFactors.FixedRatioClippedMenu
