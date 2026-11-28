import PrimeFactors.FixedRatioBudgetFrequency
import PrimeFactors.FixedRatioRankGeometry

/-!
# How many partners can an arbitrary list of rank positions reach?

The natural number k in a list designates the (k+1)st consecutive integer
in the fixed (3,2) row, before any congruence screening. Lists may vary with
the smaller prime p. At fixed p every possible partner q is tested against
the same list. A genuine sum on either side of the minimum is included.

The square-root increments decrease with k, so selecting remote or widely
separated positions preserves the upper bound for total partner count.
-/
namespace PrimeFactors.FixedRatioMenuSpacing
open Finset Real
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- Width of the kth unit interval after applying the square root to its endpoints. -/
noncomputable def increment (k : ℕ) := √((k:ℝ)+1)-√(k:ℝ)

private theorem increment_nonneg (k : ℕ) : 0 ≤ increment k :=
  sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
private theorem increment_eq (k : ℕ) : increment k=1/(√((k:ℝ)+1)+√(k:ℝ)) := by
  have pp : 0<√((k:ℝ)+1)+√(k:ℝ) := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  apply (eq_div_iff pp.ne').mpr
  unfold increment
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1),Real.sq_sqrt (Nat.cast_nonneg k)]
private theorem increment_anti : Antitone increment := by
  intro i k ik
  rw [increment_eq,increment_eq]
  apply one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _))
  have comp : (i:ℝ) ≤ k := by exact_mod_cast ik
  exact add_le_add (Real.sqrt_le_sqrt (add_le_add_right comp _)) (Real.sqrt_le_sqrt comp)

/-- The sum of the square-root increments over any B distinct positions is at most √B.
The initial B positions attain equality by telescoping. -/
theorem sum_increments (L : Finset ℕ) : ∑ k∈L, increment k ≤ √(L.card:ℝ) := by
  induction L using Finset.induction_on_max with
  | h0 => simp
  | step a s lt ih =>
    have ne : a∉s := fun m => (lt_irrefl a) (lt a m)
    have sub : s⊆range a := fun k km => mem_range.mpr (lt k km)
    have less : s.card ≤ a := (card_le_card sub).trans_eq (card_range _)
    rw [sum_insert ne,card_insert_of_not_mem ne,Nat.cast_add_one]
    exact (add_le_add (increment_anti less) ih).trans_eq (by unfold increment; ring)

private noncomputable def signed (t : ℝ) (upper : Bool) (q : ℕ) : ℝ :=
  if upper then √2*(√(q:ℝ)-t) else √2*(t-√(q:ℝ))

private theorem span_side {t : ℝ} {u : Bool} {k Y : ℕ} (S : Finset ℕ)
    (band : ∀ q∈S,q ≤ Y ∧ √(k:ℝ) ≤ signed t u q ∧ signed t u q<√((k:ℝ)+1)) :
    (S.card:ℝ) ≤ √2*√(Y:ℝ)*increment k+1 := by
  have nn := increment_nonneg k
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp only [card_empty,Nat.cast_zero]; positivity
  let l := S.min' ne
  let h := S.max' ne
  obtain ⟨ltop,llo,lhi⟩ := band l (min'_mem ..)
  obtain ⟨htop,hlo,hhi⟩ := band h (max'_mem ..)
  have d : √2*(√(h:ℝ)-√(l:ℝ)) ≤ increment k := by
    cases u <;> simp only [signed,Bool.false_eq_true,if_false,if_true] at llo lhi hlo hhi <;>
      unfold increment <;> linarith only [llo,lhi,hlo,hhi]
  have two : 0<√(2:ℝ) := by positivity
  have sep := (le_div_iff₀ two).mpr ((mul_comm ..).trans_le d)
  have add : √(h:ℝ)+√(l:ℝ) ≤ 2*√(Y:ℝ) := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast htop)) (Real.sqrt_le_sqrt (by exact_mod_cast ltop))
  have length : (h:ℝ)-l ≤ √2*√(Y:ℝ)*increment k := calc
    _ = (√(h:ℝ)-√(l:ℝ))*(√(h:ℝ)+√(l:ℝ)) := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg h),Real.sq_sqrt (Nat.cast_nonneg l)]
    _ ≤ (increment k/√2)*(2*√(Y:ℝ)) := mul_le_mul sep add (by positivity) (div_nonneg nn two.le)
    _ = _ := by
      field_simp
      linear_combination -(√(Y:ℝ)*increment k)*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  have sub : S⊆Icc l h := fun q qm => mem_Icc.mpr ⟨min'_le _ _ qm,le_max' _ _ qm⟩
  have size := card_le_card sub
  rw [Nat.card_Icc] at size
  have lh : l ≤ h := min'_le _ _ (max'_mem ..)
  have cnt : (S.card:ℝ)+l ≤ h+1 := by exact_mod_cast (show S.card+l ≤ h+1 by omega)
  linarith only [cnt,length]

/-- A finite set of integer partners whose squared signed square-root differences
land in ANY selected unit intervals. This statement holds for any center t
and partner cap Y. -/
theorem partner_spacing {t : ℝ} {Y : ℕ} (L S : Finset ℕ)
    (band : ∀ q∈S,q ≤ Y ∧ ∃ k∈L, (k:ℝ) ≤ (√2*(√(q:ℝ)-t))^2 ∧ (√2*(√(q:ℝ)-t))^2<(k:ℝ)+1) :
    (S.card:ℝ) ≤ 2*√2*√(Y:ℝ)*√(L.card:ℝ)+2*L.card := by
  let shell (k : ℕ) := S.filter fun q : ℕ => (k:ℝ) ≤ (√2*(√(q:ℝ)-t))^2 ∧ (√2*(√(q:ℝ)-t))^2<(k:ℝ)+1
  have each (k : ℕ) : ((shell k).card:ℝ) ≤ 2*(√2*√(Y:ℝ)*increment k+1) := by
    let side (u : Bool) := (shell k).filter fun q : ℕ => if u then t ≤ √(q:ℝ) else ¬t ≤ √(q:ℝ)
    have part (u : Bool) : ((side u).card:ℝ) ≤ √2*√(Y:ℝ)*increment k+1 := by
      apply span_side (t:=t) (u:=u)
      intro q qm
      obtain ⟨sm,one⟩ := mem_filter.mp qm
      obtain ⟨mem,low,high⟩ := mem_filter.mp sm
      have pos : 0 ≤ signed t u q := by
        cases u
        · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (le_of_not_ge (by simpa using one)))
        · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (by simpa using one))
      have sq : (signed t u q)^2=(√2*(√(q:ℝ)-t))^2 := by
        cases u
        · simp [signed]; ring
        · rfl
      rw [←sq] at low high
      exact ⟨(band q mem).1,Real.sqrt_le_iff.mpr ⟨pos,low⟩,(Real.lt_sqrt pos).mpr high⟩
    have size := filter_card_add_filter_neg_card_eq_card (s:=shell k) (fun q : ℕ => t ≤ √(q:ℝ))
    have counts : ((shell k).card:ℝ)=(side true).card+(side false).card := by exact_mod_cast size.symm
    linarith only [counts,part true,part false]
  have sub : S⊆L.biUnion shell := by
    intro q qm
    obtain ⟨_,k,km,low,hi⟩ := band q qm
    exact mem_biUnion.mpr ⟨k,km,mem_filter.mpr ⟨qm,low,hi⟩⟩
  have charge : (S.card:ℝ) ≤ ∑ k∈L, ((shell k).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)
  calc
    _ ≤ ∑ k∈L, 2*(√2*√(Y:ℝ)*increment k+1) := charge.trans (sum_le_sum fun k _ => each k)
    _ = 2*√2*√(Y:ℝ)*(∑ k∈L, increment k)+2*L.card := by
      simp only [mul_add,←mul_assoc,sum_add_distrib,←mul_sum,mul_one,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (sum_increments L) (by positivity)) _

open MixedPrefixSample FixedRatioBandRanks
open QuotientStripFixedRationalPrimeBand (labels radius)
open InteriorBatchPopulation (U)
private abbrev H : ℕ := 2^512
attribute [local irreducible] eligible primes ordered sample

/-- A menu is stored as zero-based offsets: offset k selects the one-based position k+1.
The menu may depend arbitrarily on the smaller prime. -/
noncomputable def reached (w : ℕ) (L : ℕ → Finset ℕ) := eligible.filter fun z =>
  ((3*z.1+2*z.2:ℕ):ℤ)∈labels (z.1*z.2) w ∧ ∃ k∈L z.1, position z.1 z.2 w=(k:ℤ)+1

/-- Exact excess of the genuine integer sum above the real row minimum. -/
theorem exact_excess (p q : ℕ) :
    3*(p:ℝ)+2*q-√(24*((p*q:ℕ):ℝ))=(√2*(√(q:ℝ)-√(3*(p:ℝ)/2)))^2 := by
  have eq : 24*((p*q:ℕ):ℝ)=16*(3*(p:ℝ)/2)*q := by push_cast; ring
  rw [eq,Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]
  rw [show √(16:ℝ)=4 by norm_num,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg q),Real.sq_sqrt (by positivity : (0:ℝ)≤3*(p:ℝ)/2)]

private theorem reached_data {L : ℕ → Finset ℕ} {p q w : ℕ} (wp : 1≤w) (wc : w≤15)
    (mem : (p,q)∈reached w L) : p∈primes ∧ q∈primes ∧ q≤U ∧
      ∃ k∈L p,(k:ℝ)≤(√2*(√(q:ℝ)-√(3*(p:ℝ)/2)))^2 ∧ (√2*(√(q:ℝ)-√(3*(p:ℝ)/2)))^2<(k:ℝ)+1 := by
  obtain ⟨el,_,k,km,rank⟩ := mem_filter.mp mem
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,cut,_⟩ := mem_ordered.mp el.1
  refine ⟨pm,qm,?_,k,km,?_⟩
  · rw [primes,mem_filter,mem_Ico] at qm
    exact qm.1.2.le.trans (by decide +kernel : 2*X≤U)
  rw [primes,mem_filter] at pm qm
  have big : (2:ℝ)^1023≤√((p*q:ℕ):ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast (show 2^2047≤p*q from cut)))
  have rlo : (1:ℝ)/2^505≤radius w := by
    unfold radius; apply div_le_div_of_nonneg_right (by exact_mod_cast wp) (by positivity)
  have rhi : radius w≤1/2 := by
    unfold radius; have t : (w:ℝ)≤15 := by exact_mod_cast wc
    linarith only [t]
  have room := mul_le_mul big rlo (by positivity : (0:ℝ)≤1/2^505) (Real.sqrt_nonneg _)
  have rel := FixedRatioRankGeometry.rank_window (Nat.mul_pos pm.2.pos qm.2.pos) rhi
    ((by norm_num : (6:ℝ)≤2^1023*(1/2^505)).trans room)
  dsimp only at rel
  rw [exact_excess,rank] at rel
  push_cast at rel
  exact ⟨by linarith only [rel.2],rel.1⟩

/-- For any per-prime assignment of at most s² ranks, the proportion of
eligible pairs reached by these unscreened positions is below s·2⁻⁴⁹⁴.
This finite bound uses no external analytic estimate. -/
theorem elementary {L : ℕ→Finset ℕ} {w s : ℕ} (wp : 1≤w) (wc : w≤15)
    (sp : 0<s) (hs : s≤2^500) (budget : ∀ p∈primes,(L p).card≤s^2) :
    2^494*(reached w L).card < s*eligible.card := by
  let row (p : ℕ) := primes.filter fun q => (p,q)∈reached w L
  have cover : reached w L⊆primes.biUnion (fun p => (row p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ qm
    obtain ⟨first,second,_⟩ := reached_data wp wc qm
    exact mem_biUnion.mpr ⟨p,first,mem_image_of_mem _ (mem_filter.mpr ⟨second,qm⟩ : q∈row p)⟩
  have price (p : ℕ) (pm : p∈primes) : (row p).card≤3*H*s := by
    have bound := partner_spacing (t:=√(3*(p:ℝ)/2)) (Y:=U) (L p) (row p) (fun q qm =>
      (reached_data wp wc (mem_filter.mp qm).2).2.2)
    have lim : ((L p).card:ℝ)≤(s:ℝ)^2 := by exact_mod_cast budget p pm
    have root := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg s,lim⟩
    have top : √(U:ℝ)=H := (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by norm_num [U,H])
    rw [top] at bound
    have R : √(2:ℝ)≤29/20 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have coeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg H : (0:ℝ)≤H)
    have leading := mul_le_mul coeff root (Real.sqrt_nonneg _) (by positivity)
    have scale : (s:ℝ)≤(H:ℝ)/20 := by
      exact (show (s:ℝ)≤(2:ℝ)^500 by exact_mod_cast hs).trans (by norm_num [H])
    have slack := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg s : (0:ℝ)≤s)
    have numeric : ((row p).card:ℝ)≤3*(H:ℝ)*s := calc
      _ ≤ _ := bound
      _ ≤ 2*((29:ℝ)/20)*H*s+2*(s:ℝ)^2 := add_le_add leading (mul_le_mul_of_nonneg_left lim (by norm_num))
      _ ≤ _ := by linear_combination 2*slack
    exact_mod_cast numeric
  have freq := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun p pm => card_image_le.trans (price p pm))
  have sc := Nat.mul_le_mul_right (primes.card*s) (by decide +kernel : 41056*(2^494*(3*H))≤X)
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  calc
    _ ≤ 41056*(2^494*(primes.card*(3*H*s))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ freq)
    _ = (41056*(2^494*(3*H)))*(primes.card*s) := by ac_rfl
    _ ≤ X*(primes.card*s) := sc
    _ = s*(X*primes.card) := by ac_rfl
    _ < s*(41056*eligible.card) := Nat.mul_lt_mul_of_pos_left SquareRootPhasePopulation.marginal sp
    _ = _ := by ac_rfl

end PrimeFactors.FixedRatioMenuSpacing
