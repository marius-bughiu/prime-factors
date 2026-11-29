import PrimeFactors.NinthPrefixExceptionalStates

/-! # Exact squared prediction error from all readings below one ninth

Only six ordered residue pairs give the ambiguous observation. Computing
the least possible quadratic loss distinguishes average accuracy from
certainty about an individual product. -/

namespace PrimeFactors.NinthPrefixPredictionError

open Finset NinthPrefixRefinement NinthPrefixExceptionalStates

abbrev Sites (k : ℕ) := {j : ℕ // 9*j<width k}
abbrev Observation (k : ℕ) := ℕ × (Sites k → ℕ)
abbrev Pair := ℕ × ℕ

noncomputable def observe (k : ℕ) (z : Pair) : Observation k :=
  ((z.1*z.2)%width k,fun j=>raw (width k) z.1 z.2 j.val)

noncomputable def zeros (k : ℕ) : Observation k := (9,fun _=>0)
noncomputable def target (z : Pair) : ℝ := if 16≤oriented (z.1+z.2) then 1 else 0

private theorem subset (k : ℕ) : exceptional (width k)⊆eligible k := by
  classical
  rw [←(ambiguous_populations k).1]; exact filter_subset ..

private theorem exceptional_iff {k : ℕ} {z : Pair} (e : z∈eligible k) :
    z∈exceptional (width k) ↔ observe k z=zeros k := by
  obtain ⟨p,q⟩:=z
  obtain ⟨lp,lq,one⟩:=mem_eligible.mp e
  have h:=needs_final_iff (k:=k) one
  rw [Nat.mod_eq_of_lt lp,Nat.mod_eq_of_lt lq] at h
  rw [←h,unique_transcript one]
  constructor
  · rintro ⟨prod,vals⟩; exact Prod.ext prod (funext fun j=>vals j.val j.property)
  · intro eq; exact ⟨congrArg Prod.fst eq,fun j hj=>congrFun (congrArg Prod.snd eq) ⟨j,hj⟩⟩

private theorem exceptional_values (k : ℕ) (z : Pair) :
    (z∈ten (width k) → target z=0) ∧ (z∈twentySix (width k) → target z=1) := by
  rcases z with ⟨p,q⟩
  constructor
  · intro hit
    obtain ⟨lp,lq,one⟩:=mem_eligible.mp (subset k (mem_union_left _ hit))
    have rep:=mem_ten.mp (by simpa only [Nat.mod_eq_of_lt lp,Nat.mod_eq_of_lt lq] using hit :
      (p%width k,q%width k)∈ten (width k))
    simp [target,((profiles (k:=k) one).1 rep).2.1]
  · intro hit
    obtain ⟨lp,lq,one⟩:=mem_eligible.mp (subset k (mem_union_right _ hit))
    have rep:=mem_twentySix.mp (by simpa only [Nat.mod_eq_of_lt lp,Nat.mod_eq_of_lt lq] using hit :
      (p%width k,q%width k)∈twentySix (width k))
    simp [target,((profiles (k:=k) one).2 rep).2.1]

noncomputable def loss (k : ℕ) (f : Observation k → ℝ) (z : Pair) := (f (observe k z)-target z)^2

/-- A real score is unrestricted. Four of the six answers have bit 0 and
two have bit 1 for the same observable word. -/
theorem on_exception (k : ℕ) (f : Observation k → ℝ) :
    ∑ z∈exceptional (width k),loss k f z = 6*(f (zeros k)-1/3)^2+4/3 := by
  obtain ⟨four,two,apart⟩:=split_counts k
  have eq (z : Pair) (hit : z∈exceptional (width k)) :=
    (exceptional_iff (subset k hit)).mp hit
  have a : ∑ z∈ten (width k), loss k f z=4*(f (zeros k))^2 := by
    calc _ = ∑ _z∈ten (width k),(f (zeros k))^2 := by
           apply sum_congr rfl; intro z h
           simp [loss,eq z (mem_union_left _ h),((exceptional_values k z).1 h)]
         _ = _ := by simp [four]
  have b : ∑ z∈twentySix (width k), loss k f z=2*(f (zeros k)-1)^2 := by
    calc _ = ∑ _z∈twentySix (width k),(f (zeros k)-1)^2 := by
           apply sum_congr rfl; intro z h
           simp [loss,eq z (mem_union_right _ h),((exceptional_values k z).2 h)]
         _ = _ := by simp [two]
  rw [exceptional_eq,sum_union apart,a,b]; ring

/-- A table giving the exact bit on unambiguous words and the conditional
mean 1/3 on the remaining word. -/
noncomputable def optimal (k : ℕ) (w : Observation k) : ℝ := by
  classical
  exact if w=zeros k then 1/3 else if h : ∃ z∈eligible k, observe k z=w then target h.choose else 0

private theorem exact_else {k : ℕ} {z : Pair} (e : z∈eligible k) (outside : z∉exceptional (width k)) :
    optimal k (observe k z)=target z := by
  classical
  have word := (exceptional_iff e).not.mp outside
  have existsRow : ∃ t∈eligible k, observe k t=observe k z := ⟨z,e,rfl⟩
  simp only [optimal,if_neg word,dif_pos existsRow]
  let t:=existsRow.choose
  have same : observe k t=observe k z := existsRow.choose_spec.2
  have one := (mem_eligible.mp e).2.2
  have unambiguous := (unique_transcript one).not.mpr (show ¬(_ ∧ _) from fun ⟨prod,vals⟩=>
    word (Prod.ext prod (funext fun j=>vals j.val j.property)))
  have sums : oriented (z.1+z.2)=oriented (t.1+t.2) := by
    by_contra diff
    exact unambiguous ⟨t.1,t.2,congrArg Prod.fst same.symm,
      fun j hj=>congrFun (congrArg Prod.snd same.symm) ⟨j,hj⟩,diff⟩
  change target t=target z
  simp only [target,sums]

/-- The minimum total squared loss over the entire eligible residue
population. Divide by its cardinality for the uniform mean squared loss. -/
theorem minimum (k : ℕ) :
    (∀ f : Observation k → ℝ, 4/3 ≤ ∑ z∈eligible k,loss k f z) ∧
    (∑ z∈eligible k,loss k (optimal k) z)=4/3 := by
  classical
  constructor
  · intro f
    have lower := on_exception k f
    have enlarge := sum_le_sum_of_subset_of_nonneg (f:=loss k f) (subset k)
      (fun i _ _ => sq_nonneg _)
    nlinarith only [lower,enlarge,sq_nonneg (f (zeros k)-1/3)]
  · have reduce : ∑ z∈eligible k,loss k (optimal k) z=∑ z∈exceptional (width k),loss k (optimal k) z := by
      symm
      apply sum_subset (subset k)
      intro z he hx
      simp [loss,exact_else he hx]
    rw [reduce,on_exception]; simp [optimal]

end PrimeFactors.NinthPrefixPredictionError
