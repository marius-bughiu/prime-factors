import PrimeFactors.FixedRatioMenuSpacing
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Which rank menus cover the most real partner values?

Before clipping to an eligible prime range, a rank k+1 corresponds to the
set of nonnegative real q with excess in [k,k+1). Writing c=3p/2, the two
branches have total length 2√(2c)(√(k+1)−√k) when k+1≤2c. The first B ranks
maximize this length among menus of B ranks in that range. For an integer
smaller coordinate p the same initial menu is optimal for every budget and
any competing ranks, including ranks for which the lower branch has reached zero.
-/
namespace PrimeFactors.FixedRatioMenuLength
open Set Finset MeasureTheory Real
open FixedRatioMenuSpacing (increment sum_increments)
open scoped Classical

noncomputable def excess (c q : ℝ) := 2*(√q-√c)^2
def sublevel (c t : ℝ) := {q : ℝ | 0≤q ∧ excess c q<t}
def shell (c : ℝ) (k : ℕ) := sublevel c ((k:ℝ)+1) \ sublevel c k
noncomputable def lower (c t : ℝ) := (√c-√(t/2))^2
noncomputable def upper (c t : ℝ) := (√c+√(t/2))^2

theorem excess_id {p q : ℝ} (pp : 0≤p) (qp : 0≤q) :
    3*p+2*q-√(24*p*q)=excess (3*p/2) q := by
  have c : 0≤3*p/2 := by positivity
  have h : √(24*p*q)=4*√q*√(3*p/2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow,mul_pow,Real.sq_sqrt qp,Real.sq_sqrt c]; ring
  rw [h]; unfold excess
  nlinarith only [Real.sq_sqrt qp,Real.sq_sqrt c]

theorem mem_shell {c q : ℝ} {k : ℕ} :
    q∈shell c k ↔ 0≤q ∧ (k:ℝ)≤excess c q ∧ excess c q<(k:ℝ)+1 := by
  change (0≤q ∧ excess c q<(k:ℝ)+1) ∧ ¬(0≤q ∧ excess c q<k) ↔ _
  constructor
  · rintro ⟨⟨qp,hi⟩,out⟩
    exact ⟨qp,le_of_not_gt (fun h => out ⟨qp,h⟩),hi⟩
  · rintro ⟨qp,lo,hi⟩
    exact ⟨⟨qp,hi⟩,fun h => (not_lt_of_ge lo) h.2⟩

private theorem gap {c t q : ℝ} (tn : 0≤t) :
    excess c q<t ↔ √c-√(t/2)<√q ∧ √q<√c+√(t/2) := by
  have s := Real.sq_sqrt (show 0≤t/2 by positivity)
  have equiv := sq_lt_sq₀ (abs_nonneg (√q-√c)) (Real.sqrt_nonneg (t/2))
  rw [sq_abs,s] at equiv
  unfold excess
  constructor
  · intro h
    have pair := abs_lt.mp (equiv.mp (by linarith only [h]))
    constructor <;> linarith only [pair.1,pair.2]
  · rintro ⟨a,b⟩
    have pair : |√q-√c|<√(t/2) := abs_lt.mpr ⟨by linarith only [a],by linarith only [b]⟩
    linarith only [equiv.mpr pair]

theorem sublevel_before {c t : ℝ} (tn : 0≤t) (room : t≤2*c) :
    sublevel c t=Ioo (lower c t) (upper c t) := by
  have nonneg : 0≤√c-√(t/2) := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith only [room]))
  have hi : 0≤√c+√(t/2) := by positivity
  ext q
  have crit (qp : 0≤q) :
      excess c q<t ↔ lower c t<q ∧ q<upper c t := by
    rw [gap tn]
    unfold lower upper
    rw [←sq_lt_sq₀ nonneg (Real.sqrt_nonneg q),←sq_lt_sq₀ (Real.sqrt_nonneg q) hi,Real.sq_sqrt qp]
  constructor
  · rintro ⟨qp,h⟩; exact (crit qp).mp h
  · rintro ⟨l,h⟩
    have qp : 0≤q := (sq_nonneg _).trans l.le
    exact ⟨qp,(crit qp).mpr ⟨l,h⟩⟩

theorem sublevel_after {c t : ℝ} (cn : 0≤c) (room : 2*c<t) :
    sublevel c t=Ico 0 (upper c t) := by
  have tn : 0≤t := by linarith only [cn,room]
  have neg : √c-√(t/2)<0 := sub_neg.mpr (Real.sqrt_lt_sqrt cn (by linarith only [room]))
  have hi : 0≤√c+√(t/2) := by positivity
  ext q
  change (0≤q ∧ excess c q<t) ↔ 0≤q ∧ q<upper c t
  apply and_congr_right
  intro qp
  rw [gap tn,and_iff_right (neg.trans_le (Real.sqrt_nonneg q)),←sq_lt_sq₀ (Real.sqrt_nonneg q) hi,Real.sq_sqrt qp]
  rfl

/-- The lower solution runs in decreasing q and the upper solution in
increasing q. At k=0 their common endpoint q=c is counted by the union once. -/
theorem two_intervals {c : ℝ} (k : ℕ) (room : (k:ℝ)+1≤2*c) :
    shell c k=Ioc (lower c (k+1)) (lower c k) ∪ Ico (upper c k) (upper c (k+1)) := by
  have old : (k:ℝ)≤2*c := by linarith only [room]
  have t : √(((k:ℝ)+1)/2)≤√c := Real.sqrt_le_sqrt (by linarith only [room])
  have step : √((k:ℝ)/2)<√(((k:ℝ)+1)/2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have lo : lower c ((k:ℝ)+1)<lower c k :=
    (sq_lt_sq₀ (sub_nonneg.mpr t) (sub_nonneg.mpr (step.le.trans t))).mpr (by linarith only [step])
  have mid : lower c k≤upper c k :=
    (sq_le_sq₀ (sub_nonneg.mpr (step.le.trans t)) (by positivity)).mpr
      (by linarith only [Real.sqrt_nonneg ((k:ℝ)/2)])
  have hi : upper c k<upper c ((k:ℝ)+1) :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith only [step])
  rw [shell,sublevel_before (by positivity) room,sublevel_before (Nat.cast_nonneg k) old]
  ext q
  change ((_ < q ∧ q < _) ∧ ¬(_ < q ∧ q < _)) ↔ ((_ < q ∧ q ≤ _) ∨ (_ ≤ q ∧ q < _))
  constructor
  · rintro ⟨⟨a,b⟩,out⟩
    by_cases near : q≤lower c k
    · exact Or.inl ⟨a,near⟩
    · exact Or.inr ⟨le_of_not_gt (fun h => out ⟨lt_of_not_ge near,h⟩),b⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨⟨a,b.trans_lt (mid.trans_lt hi)⟩,fun h => (not_lt_of_ge b) h.1⟩
    · exact ⟨⟨(lo.trans_le mid).trans_le a,b⟩,fun h => (not_lt_of_ge a) h.2⟩

private theorem cross {c t : ℝ} (cn : 0≤c) (tn : 0≤t) :
    2*√c*√(t/2)=√(2*c)*√t := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt cn,Real.sq_sqrt tn,Real.sq_sqrt (show 0≤2*c by positivity),
    Real.sq_sqrt (show 0≤t/2 by positivity)]
  ring

theorem length_before {c t : ℝ} (tn : 0≤t) (room : t≤2*c) :
    volume.real (sublevel c t)=2*√(2*c)*√t := by
  have cn : 0≤c := by linarith only [tn,room]
  rw [sublevel_before tn room,Real.volume_real_Ioo,lower,upper]
  have comp : 0≤(√c+√(t/2))^2-(√c-√(t/2))^2 := by nlinarith only [mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg (t/2))]
  rw [max_eq_left comp]
  nlinarith only [cross cn tn]

theorem length_after {c t : ℝ} (cn : 0≤c) (room : 2*c<t) :
    volume.real (sublevel c t)=c+t/2+√(2*c)*√t := by
  have tn : 0≤t := by linarith only [cn,room]
  rw [sublevel_after cn room,Real.volume_real_Ico_of_le (show 0≤upper c t from sq_nonneg _),sub_zero,upper]
  nlinarith only [Real.sq_sqrt cn,Real.sq_sqrt (show 0≤t/2 by positivity),cross cn tn]

private theorem meas {c t : ℝ} (cn : 0≤c) (tn : 0≤t) :
    MeasurableSet (sublevel c t) ∧ volume (sublevel c t)≠⊤ := by
  rcases le_or_gt t (2*c) with h|h
  · rw [sublevel_before tn h]
    exact ⟨measurableSet_Ioo,by simp [Real.volume_Ioo]⟩
  · rw [sublevel_after cn h]
    exact ⟨measurableSet_Ico,by simp [Real.volume_Ico]⟩

theorem shell_diff {c : ℝ} (cn : 0≤c) (k : ℕ) :
    volume.real (shell c k)=volume.real (sublevel c ((k:ℝ)+1))-volume.real (sublevel c k) := by
  unfold shell
  exact measureReal_diff (s₁:=sublevel c ((k:ℝ)+1)) (s₂:=sublevel c k) (fun q ⟨qp,lt⟩ => ⟨qp,lt.trans (lt_add_one _)⟩)
    (meas cn (Nat.cast_nonneg k)).1 (meas cn (show 0≤(k:ℝ)+1 by positivity)).2

theorem shell_length {c : ℝ} (k : ℕ) (room : (k:ℝ)+1≤2*c) :
    volume.real (shell c k)=2*√(2*c)*increment k := by
  have cn : 0≤c := by linarith only [room,Nat.cast_nonneg (α:=ℝ) k]
  rw [shell_diff cn,length_before (by positivity) room,length_before (Nat.cast_nonneg k) (by linarith only [room]),increment]
  ring

/-- Once both endpoints exceed 2c, the lower branch has disappeared. -/
theorem shell_length_late {c : ℝ} (cn : 0≤c) (k : ℕ) (late : 2*c<k) :
    volume.real (shell c k)=1/2+√(2*c)*increment k := by
  rw [shell_diff cn,length_after cn (late.trans (lt_add_one _)),length_after cn late,increment]
  ring

theorem shell_disjoint (c : ℝ) {i j : ℕ} (ne : i≠j) : Disjoint (shell c i) (shell c j) := by
  apply Set.disjoint_left.mpr
  intro q qi qj
  obtain ⟨_,li,hi⟩ := mem_shell.mp qi
  obtain ⟨_,lj,hj⟩ := mem_shell.mp qj
  rcases lt_or_gt_of_ne ne with a|a
  · have b : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
    exact (hi.trans_le (b.trans lj)).false
  · have b : (j:ℝ)+1≤ i := by exact_mod_cast (show j+1≤ i by omega)
    exact (hj.trans_le (b.trans li)).false

theorem menu_measure {c : ℝ} (cn : 0≤c) (S : Finset ℕ) :
    volume.real (⋃ k∈S, shell c k)=∑k∈S,volume.real (shell c k) := by
  refine measureReal_biUnion_finset (fun _ _ _ _ ne => shell_disjoint c ne) ?_ ?_
  · intro k _
    exact (meas cn (show 0≤(k:ℝ)+1 by positivity)).1.diff (meas cn (Nat.cast_nonneg k)).1
  · intro k _
    exact measure_ne_top_of_subset Set.diff_subset (meas cn (show 0≤(k:ℝ)+1 by positivity)).2

theorem menu_bound {c : ℝ} (cn : 0≤c) (S : Finset ℕ) (room : ∀ k∈S,(k:ℝ)+1≤2*c) :
    volume.real (⋃ k∈S, shell c k)≤2*√(2*c)*√(S.card:ℝ) := by
  rw [menu_measure cn,Finset.sum_congr rfl (fun k km => shell_length k (room k km)),←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_increments S) (by positivity)

theorem first_menu {c : ℝ} (cn : 0≤c) (B : ℕ) (room : (B:ℝ)≤2*c) :
    volume.real (⋃ k∈Finset.range B, shell c k)=2*√(2*c)*√(B:ℝ) := by
  rw [menu_measure cn]
  have h (k : ℕ) (m : k∈Finset.range B) : (k:ℝ)+1≤2*c :=
    (by exact_mod_cast Finset.mem_range.mp m : (k:ℝ)+1≤B).trans room
  rw [Finset.sum_congr rfl (fun k km => shell_length k (h k km)),←Finset.mul_sum]
  congr 1
  simpa only [increment,Nat.cast_add_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] using
    (Finset.sum_range_sub (fun n : ℕ => √(n:ℝ)) B)

theorem first_three_two {p : ℝ} (pp : 0≤p) (B : ℕ) (room : (B:ℝ)≤3*p) :
    volume.real (⋃ k∈Finset.range B, shell (3*p/2) k)=2*√(3*p*B) := by
  rw [first_menu (by positivity) B (by linarith only [room]),show 2*(3*p/2)=3*p by ring,
    Real.sqrt_mul (show 0≤3*p by positivity),mul_assoc]

/-- For integer coordinates the same half-open convention is exactly the
one-based position measured from the stationary lower endpoint. -/
theorem rank_iff {p q w k : ℕ} (pos : 0<p*q)
    (small : QuotientStripFixedRationalPrimeBand.radius w≤1/2)
    (room : 6≤Real.sqrt ((p*q:ℕ):ℝ)*QuotientStripFixedRationalPrimeBand.radius w) :
    FixedRatioBandRanks.position p q w=(k:ℤ)+1 ↔ (q:ℝ)∈shell (3*(p:ℝ)/2) k := by
  obtain ⟨low,hi⟩ := FixedRatioRankGeometry.rank_window pos small room
  push_cast at low hi
  rw [←mul_assoc 24 (p:ℝ) q,excess_id (Nat.cast_nonneg p) (Nat.cast_nonneg q)] at low hi
  rw [mem_shell]
  constructor
  · intro eq
    rw [eq] at low hi
    push_cast at low hi
    exact ⟨Nat.cast_nonneg _,by linarith only [hi],by linarith only [low]⟩
  · rintro ⟨_,kl,kh⟩
    have a : (k:ℤ)<FixedRatioBandRanks.position p q w := by exact_mod_cast kl.trans_lt low
    have b : FixedRatioBandRanks.position p q w<(k:ℤ)+2 := by
      exact_mod_cast (show (FixedRatioBandRanks.position p q w:ℝ)<k+2 by linarith only [kh,hi])
    omega

open private PrimeFactors.FixedRatioMenuSpacing.increment_eq
  PrimeFactors.FixedRatioMenuSpacing.increment_anti from PrimeFactors.FixedRatioMenuSpacing

private theorem after_inclusive {c t : ℝ} (cn : 0≤c) (late : 2*c≤t) :
    volume.real (sublevel c t)=c+t/2+√(2*c)*√t := by
  rcases late.eq_or_lt with rfl|h
  · rw [length_before (by positivity) le_rfl]
    nlinarith only [Real.sq_sqrt (show 0≤2*c by positivity)]
  · exact length_after cn h

private theorem late_width {c : ℝ} (cn : 0≤c) (k : ℕ) (late : 2*c≤k) :
    volume.real (shell c k)=1/2+√(2*c)*increment k := by
  rw [shell_diff cn,after_inclusive cn (late.trans (by linarith)),after_inclusive cn late,increment]
  ring

private theorem early_ge_one {c : ℝ} {k : ℕ} (room : (k:ℝ)+1≤2*c) :
    1≤volume.real (shell c k) := by
  rw [shell_length k room,PrimeFactors.FixedRatioMenuSpacing.increment_eq,←div_eq_mul_one_div]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _))).mpr
  have high := Real.sqrt_le_sqrt room
  have near := Real.sqrt_le_sqrt (show (k:ℝ)≤k+1 by linarith)
  linarith only [high,near]

private theorem late_le_one {c : ℝ} (cn : 0≤c) (k : ℕ) (late : 2*c≤k) :
    volume.real (shell c k)≤1 := by
  rw [late_width cn k late,PrimeFactors.FixedRatioMenuSpacing.increment_eq,←div_eq_mul_one_div]
  have den := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (show 0<(k:ℝ)+1 by positivity)) (Real.sqrt_nonneg (k:ℝ))
  have small : √(2*c)/(√((k:ℝ)+1)+√(k:ℝ))≤1/2 := by
    apply (div_le_iff₀ den).mpr
    have a := Real.sqrt_le_sqrt late
    have b := Real.sqrt_le_sqrt (show (k:ℝ)≤k+1 by linarith)
    linarith only [a,b]
  linarith only [small]

/-- For an integral smaller coordinate the change of branch occurs at the
integer rank boundary 3p. The full nonnegative-q shell lengths decrease,
including across that boundary. -/
theorem decreasing (p : ℕ) : Antitone (fun k : ℕ => volume.real (shell (3*(p:ℝ)/2) k)) := by
  intro i j h
  let c := 3*(p:ℝ)/2
  change volume.real (shell c j)≤volume.real (shell c i)
  have cn : 0≤c := by dsimp [c]; positivity
  have b : 2*c=(3*p:ℕ) := by dsimp [c]; push_cast; ring
  rcases lt_or_ge j (3*p) with a|a
  · have js : (j:ℝ)+1≤2*c := by rw [b]; exact_mod_cast a
    have is : (i:ℝ)+1≤2*c := by rw [b]; exact_mod_cast h.trans_lt a
    rw [shell_length j js,shell_length i is]
    exact mul_le_mul_of_nonneg_left (PrimeFactors.FixedRatioMenuSpacing.increment_anti h) (by positivity)
  · have jl : 2*c≤j := by rw [b]; exact_mod_cast a
    rcases lt_or_ge i (3*p) with f|f
    · have is : (i:ℝ)+1≤2*c := by rw [b]; exact_mod_cast f
      exact (late_le_one cn j jl).trans (early_ge_one is)
    · have il : 2*c≤ i := by rw [b]; exact_mod_cast f
      rw [late_width cn j jl,late_width cn i il]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (PrimeFactors.FixedRatioMenuSpacing.increment_anti h) (by positivity)) _

/-- Compare an arbitrary menu to the initial segment by pairing the omitted
initial positions and the same number of extra later positions. -/
private theorem take_first (S : Finset ℕ) (f : ℕ→ℝ) (anti : Antitone f) :
    ∑ k∈S,f k ≤∑ k∈Finset.range S.card,f k := by
  let A := Finset.range S.card
  have cards : (S \ A).card=(A \ S).card := card_sdiff_comm (by simp [A])
  have below (k : ℕ) (m : k∈A \ S) : f S.card≤f k := anti (mem_range.mp (mem_sdiff.mp m).1).le
  have above (k : ℕ) (m : k∈S \ A) : f k≤f S.card := anti (Nat.le_of_not_lt (fun h => (mem_sdiff.mp m).2 (mem_range.mpr h)))
  have a := sum_le_sum above
  have b := sum_le_sum below
  simp only [sum_const,nsmul_eq_mul,cards] at a b
  have low := Finset.sum_sdiff (f:=f) (show A⊆S∪A from subset_union_right)
  have high := Finset.sum_sdiff (f:=f) (show S⊆S∪A from subset_union_left)
  simp only [Finset.union_sdiff_right] at low
  rw [Finset.union_comm,Finset.union_sdiff_right] at high
  rw [Finset.union_comm A S] at high
  change _ ≤ ∑ k∈A, f k
  linarith only [a,b,low,high]

theorem optimal (p : ℕ) (S : Finset ℕ) :
    volume.real (⋃ k∈S,shell (3*(p:ℝ)/2) k) ≤
    volume.real (⋃ k∈Finset.range S.card,shell (3*(p:ℝ)/2) k) := by
  rw [menu_measure (by positivity),menu_measure (by positivity)]
  exact take_first S _ (decreasing p)

theorem all_ranks (p : ℕ) (S : Finset ℕ) (budget : S.card≤3*p) :
    volume.real (⋃ k∈S,shell (3*(p:ℝ)/2) k) ≤ 2*√(3*(p:ℝ)*S.card) :=
  (optimal p S).trans_eq (first_three_two (Nat.cast_nonneg p) _ (by exact_mod_cast budget))

theorem initial_region (c : ℝ) (B : ℕ) : (⋃ k∈Finset.range B, shell c k)=sublevel c B := by
  induction B with
  | zero =>
    have empty : sublevel c 0=∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun q h =>
      (not_lt_of_ge (show 0≤excess c q by unfold excess; positivity)) h.2)
    simp [empty]
  | succ n ih =>
    rw [Finset.range_succ, Finset.set_biUnion_insert,ih,Nat.cast_add_one]
    apply Set.diff_union_of_subset
    exact (fun q ⟨qp,en⟩ => ⟨qp,en.trans (lt_add_one _)⟩)

theorem first_after {p : ℝ} (pp : 0≤p) (B : ℕ) (large : 3*p≤B) :
    volume.real (⋃ k∈Finset.range B,shell (3*p/2) k)=3*p/2+B/2+√(3*p*B) := by
  rw [initial_region,after_inclusive (by positivity) (by linarith only [large]),
    show 2*(3*p/2)=3*p by ring,Real.sqrt_mul (show 0≤3*p by positivity)]

end PrimeFactors.FixedRatioMenuLength
