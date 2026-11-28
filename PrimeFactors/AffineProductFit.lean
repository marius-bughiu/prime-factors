import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Completeness of the finite affine-fit sweep

The observations are rational and have distinct product coordinates. A line
covers an observation when its vertical error is at most the rational radius.
Translating the line up makes the top of one attained error interval tight.
With this anchor fixed, the lower endpoints of the remaining closed slope
intervals suffice. No rounding of a real slope is required.
-/

namespace PrimeFactors.AffineProductFit
open Finset
abbrev Point := ℚ × ℚ

def Fits (r : ℚ) (m c : ℝ) (z : Point) : Prop :=
  |m*z.1+c-z.2| ≤ r

/-- Intercept fixing the prediction at the top of the anchor's error interval. -/
noncomputable def intercept (r : ℚ) (i : Point) (m : ℚ) : ℚ := i.2+r-m*i.1

noncomputable def lower (r : ℚ) (i j : Point) : ℚ :=
  if i.1<j.1 then (j.2-i.2-2*r)/(j.1-i.1) else (i.2-j.2)/(i.1-j.1)

noncomputable def upper (r : ℚ) (i j : Point) : ℚ :=
  if i.1<j.1 then (j.2-i.2)/(j.1-i.1) else (i.2+2*r-j.2)/(i.1-j.1)

/-- The slope interval is closed at both ends, even when its length is zero. -/
theorem interval {r : ℚ} {i j : Point} {m : ℝ} (ne : i.1≠j.1) :
    Fits r m (i.2+(r:ℝ)-m*i.1) j ↔ (lower r i j:ℝ)≤m ∧ m≤(upper r i j:ℝ) := by
  rcases lt_or_gt_of_ne ne with h|h
  · have pos : 0<(j.1:ℝ)-i.1 := sub_pos.mpr (by exact_mod_cast h)
    unfold Fits lower upper
    rw [if_pos h,if_pos h,abs_le]
    push_cast
    rw [div_le_iff₀ pos,le_div_iff₀ pos]
    constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith only [lo,hi]
  · have pos : 0<(i.1:ℝ)-j.1 := sub_pos.mpr (by exact_mod_cast h)
    unfold Fits lower upper
    have nh : ¬i.1<j.1 := not_lt_of_gt h
    rw [if_neg nh,if_neg nh,abs_le]
    push_cast
    rw [div_le_iff₀ pos,le_div_iff₀ pos]
    constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith only [lo,hi]

private theorem anchor_fits {r : ℚ} (hr : 0≤r) (i : Point) (s : ℚ) :
    Fits r s (intercept r i s) i := by
  unfold Fits intercept
  push_cast
  rw [show (s:ℝ)*i.1+(i.2+r-s*i.1)-i.2 = r by ring, abs_of_nonneg (by exact_mod_cast hr)]

/-- A candidate the census actually considers: a lower endpoint at a second
observation, or slope zero when the entire table consists of one observation. -/
def Candidate (S : Finset Point) (r : ℚ) (i : Point) (s : ℚ) : Prop :=
  (S={i} ∧ s=0) ∨ ∃ j∈S, j≠i ∧ s=lower r i j

private theorem fallback {S : Finset Point} {i : Point} (hi : i∈S) (r : ℚ) :
    ∃ s, Candidate S r i s := by
  by_cases more : (S.erase i).Nonempty
  · obtain ⟨j,hj⟩ := more
    exact ⟨lower r i j, Or.inr ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1,rfl⟩⟩
  · refine ⟨0, Or.inl ⟨?_,rfl⟩⟩
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      by_contra diff
      exact more ⟨j,mem_erase.mpr ⟨diff,hj⟩⟩
    · rintro rfl; exact hi

/-- Every nonempty successful subset admits an attained anchor. For two or
more successful inputs its rational slope endpoint is attained by another
input of that same subset. For a singleton, any candidate at the anchor works. -/
theorem cover_subset {S T : Finset Point} {r : ℚ} {m c : ℝ}
    (hr : 0≤r) (sub : T⊆S) (pop : T.Nonempty)
    (distinct : Set.InjOn Prod.fst (↑T : Set Point))
    (success : ∀ z∈T, Fits r m c z) :
    ∃ i∈T, ∃ s : ℚ, Candidate S r i s ∧
      ((T.erase i).Nonempty → ∃ j∈T.erase i, s=lower r i j) ∧
      ∀ z∈T, Fits r s (intercept r i s) z := by
  obtain ⟨i,hi,least⟩ := T.exists_min_image (fun z : Point => (z.2:ℝ)+r-m*z.1) pop
  have anchor := (abs_le.mp (success i hi)).2
  have translated (z : Point) (hz : z∈T) : Fits r m (i.2+(r:ℝ)-m*i.1) z := by
    have low := (abs_le.mp (success z hz)).1
    have high := least z hz
    apply abs_le.mpr
    constructor <;> linarith only [anchor,low,high]
  by_cases many : (T.erase i).Nonempty
  · obtain ⟨j,hj,largest⟩ := (T.erase i).exists_max_image (lower r i) many
    have bounds (z : Point) (hz : z∈T.erase i) :=
      (interval (m:=m) (fun eqn => (mem_erase.mp hz).1.symm (distinct hi (mem_erase.mp hz).2 eqn))).mp
        (translated z (mem_erase.mp hz).2)
    refine ⟨i,hi,lower r i j,Or.inr ⟨j,sub (mem_erase.mp hj).2,(mem_erase.mp hj).1,rfl⟩,
      fun _ => ⟨j,hj,rfl⟩,?_⟩
    intro z hz
    by_cases same : z=i
    · subst z
      exact anchor_fits hr i _
    · have ze := mem_erase.mpr ⟨same,hz⟩
      have ne : i.1≠z.1 := fun eqn => same (distinct hi hz eqn).symm
      unfold intercept
      push_cast
      apply (interval ne).mpr
      exact ⟨by exact_mod_cast largest z ze,(bounds j hj).1.trans (bounds z ze).2⟩
  · obtain ⟨s,hc⟩ := fallback (sub hi) r
    refine ⟨i,hi,s,hc,fun h => (many h).elim,?_⟩
    intro z hz
    have same : z=i := Classical.byContradiction fun h => many ⟨z,mem_erase.mpr ⟨h,hz⟩⟩
    subst z
    exact anchor_fits hr i _

/-- A line returned by the finite candidate sweep covers every success of the
given real line. The result also covers an input line with no successful rows. -/
theorem complete {S : Finset Point} (pop : S.Nonempty) {r : ℚ} (hr : 0≤r)
    (distinct : Set.InjOn Prod.fst (↑S : Set Point)) (m c : ℝ) :
    ∃ i∈S, ∃ s : ℚ, Candidate S r i s ∧
      ∀ z∈S, Fits r m c z → Fits r s (intercept r i s) z := by
  classical
  let T := S.filter (Fits r m c)
  have sub : T⊆S := filter_subset _ _
  by_cases hit : T.Nonempty
  · obtain ⟨i,hi,s,hc,_,all⟩ := cover_subset hr sub hit (distinct.mono sub)
      (fun z hz => (mem_filter.mp hz).2)
    exact ⟨i,sub hi,s,hc,fun z hz ok => all z (mem_filter.mpr ⟨hz,ok⟩)⟩
  · obtain ⟨i,hi⟩ := pop
    obtain ⟨s,hc⟩ := fallback hi r
    exact ⟨i,hi,s,hc,fun z hz ok => (hit ⟨z,mem_filter.mpr ⟨hz,ok⟩⟩).elim⟩

/-- The integer endpoint keys used by the bounded sweep preserve strict order.
The positive denominators need not be reduced and the slopes may be negative. -/
theorem endpoint_key_lt {a b d e D : ℤ} (dp : 0<d) (ep : 0<e) (dd : d≤D) (ed : e≤D)
    (order : (a:ℚ)/d < (b:ℚ)/e) :
    ⌊(D:ℚ)^2*(a/d:ℚ)⌋ < ⌊(D:ℚ)^2*(b/e:ℚ)⌋ := by
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  have eq : (0:ℚ)<e := by exact_mod_cast ep
  have cross : a*e<b*d := by exact_mod_cast (div_lt_div_iff₀ dq eq).mp order
  have det : (1:ℚ)≤(b:ℚ)*d-a*e := by exact_mod_cast (by omega : 1≤b*d-a*e)
  have cap : (d:ℚ)*e≤(D:ℚ)^2 := by
    rw [sq]
    exact_mod_cast mul_le_mul dd ed ep.le (dp.trans_le dd).le
  have gain := mul_le_mul_of_nonneg_left det (sq_nonneg (D:ℚ))
  have sep : (D:ℚ)^2*(a/d:ℚ)+1 ≤ (D:ℚ)^2*(b/e:ℚ) := by
    rw [←mul_div_assoc,←mul_div_assoc,div_add_one dq.ne',div_le_div_iff₀ dq eq]
    nlinarith only [cap,gain]
  have floors := Int.floor_le_floor sep
  rw [Int.floor_add_one] at floors
  omega

end PrimeFactors.AffineProductFit
