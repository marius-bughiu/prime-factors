import PrimeFactors.QuotientStripIntegerRadius
import Mathlib.Tactic

/-! Count exactly which integers with cube root r need the extra unit in the
gap radius at a given multiplier. The sample space is all integers in the
cube shell, before imposing any condition on prime factors. -/
namespace PrimeFactors.QuotientStripRadiusPopulation
open Finset QuotientStripIntegerRadius

/-- In either half of the cube shell put A = (r+1)*(t+1)^2.
The wider integer-gap radius applies exactly in the final floor(A/(16sk+1)) slots. -/
theorem last_slots {A n s k : ℕ} (below : n<A) :
    16*s*k*(A-n) ≤ n ↔ A-n≤A/(16*s*k+1) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0<16*s*k+1)]
  have eq := Nat.sub_add_cancel below.le
  constructor <;> intro h <;> nlinarith only [eq,h]

/-- The slice [A-width,A) with the wide radius is a plain integer interval. -/
theorem slice_card {A width s k : ℕ} (wa : width≤A)
    (fit : A/(16*s*k+1)≤width) :
    ((Ico (A-width) A).filter (fun n => 16*s*k*(A-n)≤n)).card=A/(16*s*k+1) := by
  have eq : (Ico (A-width) A).filter (fun n => 16*s*k*(A-n)≤n) =
      Ico (A-A/(16*s*k+1)) A := by
    ext n
    simp only [mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨lo,hi⟩,h⟩
      have := (last_slots hi).mp h
      exact ⟨by omega,hi⟩
    · rintro ⟨lo,hi⟩
      exact ⟨⟨by omega,hi⟩,(last_slots hi).mpr (by omega)⟩
  rw [eq,Nat.card_Ico]
  exact Nat.sub_sub_self (fit.trans wa)

/-- The count is strictly less than one in 24k of all integers in this shell.
This elementary population says nothing about the distribution of semiprimes. -/
theorem shell_fraction (r k : ℕ) (rp : 0<r) :
    let s := r+1
    let m := 16*s*k+1
    24*k*(s*r^2/m+s^3/m)<s^3-r^3 := by
  let s := r+1
  let m := 16*s*k+1
  let U := s*r^2/m
  let V := s^3/m
  change 24*k*(U+V)<s^3-r^3
  have h1 : U*(16*s*k+1)≤s*r^2 := Nat.div_mul_le_self _ _
  have h2 : V*(16*s*k+1)≤s^3 := Nat.div_mul_le_self _ _
  have ss : 0<s := Nat.succ_pos _
  have strict : (16*k*(U+V))*s < (r^2+s^2)*s := by
    by_cases h : U+V=0
    · rw [h,mul_zero,zero_mul]
      positivity
    · have pos : 0<U+V := Nat.pos_of_ne_zero h
      nlinarith only [h1,h2,pos]
  have one := Nat.lt_of_mul_lt_mul_right strict
  dsimp [s] at one ⊢
  have expand : (r+1)^3-r^3=3*r^2+3*r+1 := by
    rw [show (r+1)^3=(3*r^2+3*r+1)+r^3 by ring,Nat.add_sub_cancel]
  rw [expand]
  nlinarith only [show 16*k*(U+V)+1 ≤ r^2+(r+1)^2 from one]

noncomputable def widerInputs (r k : ℕ) : Finset ℕ :=
  (Ico (r^3) ((r+1)^3)).filter (fun N => k≤cutoff N r)

theorem exact_count {r k : ℕ} (rp : 0<r) (kp : 0<k) :
    let s := r+1
    let M := 16*s*k+1
    (widerInputs r k).card = s*r^2/M+s^3/M := by
  classical
  let s := r+1
  let mid := s*r^2
  let top := s^3
  let M := 16*s*k+1
  let A := (Ico (r^3) mid).filter (fun n => 16*s*k*(mid-n)≤n)
  let B := (Ico mid top).filter (fun n => 16*s*k*(top-n)≤n)
  have mlo : r^3≤mid := by dsimp [mid,s]; nlinarith only [Nat.zero_le (r^2)]
  have mhi : mid≤top := by dsimp [mid,top,s]; ring_nf; omega
  have spos : 0<s := Nat.succ_pos _
  have eq : widerInputs r k=A∪B := by
    ext n
    simp only [widerInputs,A,B,mem_union,mem_filter,mem_Ico]
    by_cases lower : n<mid
    · have baseEq : base n r=r-1 := by
        unfold base
        rw [if_neg (by simpa [mid,s,mul_comm] using (Nat.not_le_of_lt lower))]
      have cut : cutoff n r=n/(16*s*(mid-n)) := by
        unfold cutoff deficit
        rw [baseEq,Nat.sub_add_cancel rp]
      rw [cut,Nat.le_div_iff_mul_le (by have := Nat.sub_pos_of_lt lower; positivity)]
      rw [show k*(16*s*(mid-n))=16*s*k*(mid-n) by ring]
      change ((r^3≤n ∧ n<top) ∧ _) ↔ _
      omega
    · have baseEq : base n r=r := by
        unfold base
        rw [if_pos (by simpa [mid,s,mul_comm] using Nat.le_of_not_gt lower)]
      by_cases bound : n<top
      · have cut : cutoff n r=n/(16*s*(top-n)) := by
          unfold cutoff deficit
          rw [baseEq,show (r+1)*(r+1)^2=top by dsimp [top,s]; ring]
        rw [cut,Nat.le_div_iff_mul_le (by have := Nat.sub_pos_of_lt bound; positivity)]
        rw [show k*(16*s*(top-n))=16*s*k*(top-n) by ring]
        change ((r^3≤n ∧ n<top) ∧ _) ↔ _
        omega
      · change ((r^3≤n ∧ n<top) ∧ _) ↔ _
        omega
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro n ha hb
    exact Nat.not_le_of_lt (mem_Ico.mp (mem_filter.mp ha).1).2 (mem_Ico.mp (mem_filter.mp hb).1).1
  have den : s≤M := by
    dsimp [M]
    have h := Nat.le_mul_of_pos_right (16*s) kp
    omega
  have acap : mid/M≤r^2 := by
    apply Nat.div_le_of_le_mul'
    exact Nat.mul_le_mul_right (r^2) den
  have bcap : top/M≤top-mid := by
    have small : top/M≤s^2 := by
      apply Nat.div_le_of_le_mul'
      calc top = s^2*s := by dsimp [top]; ring
           _ ≤ _ := by simpa only [mul_comm] using Nat.mul_le_mul_left (s^2) den
    apply small.trans
    have expand : top=mid+(s^2+s*r) := by dsimp [mid,top,s]; ring
    omega
  have low : mid-(r^2)=r^3 := by
    rw [show mid=r^3+r^2 by dsimp [mid,s]; ring,Nat.add_sub_cancel]
  have ca : A.card=mid/M := by
    have h := slice_card (A:=mid) (width:=r^2) (s:=s) (k:=k)
      (by dsimp [mid]; exact Nat.le_mul_of_pos_left _ spos) acap
    rwa [low] at h
  have cb : B.card=top/M := by
    have h := slice_card (A:=top) (width:=top-mid) (s:=s) (k:=k)
      (Nat.sub_le _ _) bcap
    rwa [Nat.sub_sub_self mhi] at h
  exact eq ▸ (card_union_of_disjoint disj).trans (congrArg₂ (·+·) ca cb)

/-- Strict one-in-24k upper fraction for the actual cutoff selector. -/
theorem fraction {r k : ℕ} (rp : 0<r) (kp : 0<k) :
    24*k*(widerInputs r k).card < ((r+1)^3-r^3) := by
  rw [exact_count rp kp]
  exact shell_fraction r k rp

/-- Double-count the (input, multiplier) pairs using the wider radius. -/
theorem total_columns (r : ℕ) :
    ∑ N ∈ Ico (r^3) ((r+1)^3), min r (cutoff N r) =
      ∑ k ∈ Icc 1 r, (widerInputs r k).card := by
  classical
  calc
    _ = ∑ N ∈ Ico (r^3) ((r+1)^3), ((Icc 1 r).filter (fun k => k≤cutoff N r)).card := by
      apply sum_congr rfl
      intro N _
      have same : (Icc 1 r).filter (fun k => k≤cutoff N r)=Icc 1 (min r (cutoff N r)) := by
        ext k
        simp only [mem_filter,mem_Icc,le_min_iff]
        tauto
      rw [same,Nat.card_Icc]
      omega
    _ = _ := by
      simp only [widerInputs,card_eq_sum_ones,sum_filter]
      rw [sum_comm]

/-- Under the uniform distribution on all integers in one cube shell, the
expected number of wider columns before the cap r is less than H_r/24. -/
theorem harmonic_mean {r : ℕ} (rp : 0<r) :
    (↑(∑ N ∈ Ico (r^3) ((r+1)^3), min r (cutoff N r)) : ℚ) <
      (↑((r+1)^3-r^3 : ℕ) : ℚ)/24 * ∑ k ∈ Icc 1 r, (1:ℚ)/k := by
  rw [total_columns,Nat.cast_sum,mul_sum]
  apply sum_lt_sum_of_nonempty (nonempty_Icc.mpr rp)
  intro k hk
  have kp := (mem_Icc.mp hk).1
  have result : 24*(k:ℚ)*((widerInputs r k).card:ℚ) < ↑((r+1)^3-r^3 : ℕ) := by
    exact_mod_cast fraction rp kp
  have pos : (0:ℚ)<k := by exact_mod_cast kp
  rw [one_div,← div_eq_mul_inv,lt_div_iff₀ pos,lt_div_iff₀ (by norm_num : (0:ℚ)<24)]
  nlinarith only [result]

end PrimeFactors.QuotientStripRadiusPopulation
