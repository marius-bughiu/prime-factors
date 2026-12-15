import PrimeFactors.PascalIntervalStability

/-! Exact field score bounds eliminate two of the five observation primes
when minimizing the expected surviving fraction. -/
namespace PrimeFactors.PascalThreeChoice
open Finset PascalFiveClassChooser PascalIntervalStability

private noncomputable def count {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) : ℕ :=
  ∑ c : F, ((univ : Finset F).filter (fun x => x≠0 ∧ x*(x^2-3*x+2-c)=a)).card^2

private theorem eq_count {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    PascalReadingSurvivors.mass a=count a := by
  apply sum_congr rfl
  intro c _
  congr 2
  ext x
  simp only [PascalReadingValueSet.inputs,PascalReadingValueSet.domain,mem_filter,mem_erase,
    mem_univ,and_true,true_and]
  by_cases nz : x=0
  · simp [nz]
  · simp only [nz,not_false_eq_true,true_and,PascalReadingCurve.reading]
    field_simp [nz]
    constructor <;> intro eq <;> linear_combination eq

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem mass17 : ∀ a : ZMod 17, a≠0 → 22 ≤ count a := by decide +kernel
private theorem mass19 : ∀ a : ZMod 19, a≠0 → 26 ≤ count a := by decide +kernel
private theorem mass23 : ∀ a : ZMod 23, a≠0 → 34 ≤ count a := by decide +kernel
private theorem mass29 : ∀ a : ZMod 29, a≠0 → 46 ≤ count a := by decide +kernel
private theorem mass31 : ∀ a : ZMod 31, a≠0 → count a≤68 := by decide +kernel

/-- Each extremal numerator is attained by a nonzero product parameter. -/
theorem attained :
    PascalReadingSurvivors.mass (13 : ZMod 17) = 22 ∧
    PascalReadingSurvivors.mass (10 : ZMod 19) = 26 ∧
    PascalReadingSurvivors.mass (16 : ZMod 23) = 34 ∧
    PascalReadingSurvivors.mass (9 : ZMod 29) = 46 ∧
    PascalReadingSurvivors.mass (18 : ZMod 31) = 68 := by
  simp only [eq_count]
  decide +kernel

/-- Sharp lower bounds for the first four scores and an upper bound at 31. -/
theorem bounds (a : Vec) :
    11/128≤uniformScore 0 (a 0) ∧ 13/162≤uniformScore 1 (a 1) ∧
    17/242≤uniformScore 2 (a 2) ∧ 23/392≤uniformScore 3 (a 3) ∧
    uniformScore 4 (a 4)≤17/225 := by
  unfold uniformScore
  simp only [eq_count]
  have h0 := mass17 _ (a 0).ne_zero
  have h1 := mass19 _ (a 1).ne_zero
  have h2 := mass23 _ (a 2).ne_zero
  have h3 := mass29 _ (a 3).ne_zero
  have h4 := mass31 _ (a 4).ne_zero
  rw [show prime 0-1=16 by decide,show prime 1-1=18 by decide,
    show prime 2-1=22 by decide,show prime 3-1=28 by decide,show prime 4-1=30 by decide]
  exact ⟨by linarith only [show (22:ℝ) ≤ count (a 0).val by exact_mod_cast h0],
    by linarith only [show (26:ℝ) ≤ count (a 1).val by exact_mod_cast h1],
    by linarith only [show (34:ℝ) ≤ count (a 2).val by exact_mod_cast h2],
    by linarith only [show (46:ℝ) ≤ count (a 3).val by exact_mod_cast h3],
    by linarith only [show (count (a 4).val:ℝ)≤68 by exact_mod_cast h4]⟩

private theorem eliminates (a : Vec) :
    uniformScore 4 (a 4)<uniformScore 0 (a 0) ∧ uniformScore 4 (a 4)<uniformScore 1 (a 1) := by
  obtain ⟨h0,h1,_,_,h4⟩ := bounds a
  exact ⟨by linarith,by linarith⟩

/-- In a stable interval a minimizer among the three remaining field scores
is also strictly best among all five actual interval scores. -/
theorem three {lo hi : ℕ} (a : Vec) (large : 16934400<(candidates lo hi).card)
    {i : Fin 5} (best : ∀ j : Fin 5, 2 ≤ j →
       uniformScore i (a i)≤uniformScore j (a j)) {j : Fin 5} (other : i≠j) :
    intervalScore lo hi i (a i) < intervalScore lo hi j (a j) := by
  apply strict_order _ _ large
  have h4 := best 4 (by decide)
  have cut := eliminates a
  by_cases remaining : 2 ≤ j
  · exact (best j remaining).lt_of_ne (no_ties other _ _)
  · have cases : j=0 ∨ j=1 := by omega
    rcases cases with rfl|rfl
    · exact h4.trans_lt cut.1
    · exact h4.trans_lt cut.2

/-- Once 29 or 31 attains the best possible score at 23 or better, there
is no need to evaluate the parameter at 23. Different primes cannot tie. -/
theorem skip23 {lo hi : ℕ} (a : Vec) (large : 16934400<(candidates lo hi).card)
    {i : Fin 5} (among : i=3 ∨ i=4) (good : uniformScore i (a i)≤17/242) :
    intervalScore lo hi i (a i) < intervalScore lo hi 2 (a 2) :=
  strict_order _ _ large ((good.trans (bounds a).2.2.1).lt_of_ne
    (no_ties (by rcases among with rfl|rfl <;> decide) _ _))

/-- When the first lookup at 31 meets the lower bound at 29, it already
selects the unique interval minimizer, without inspecting any other score. -/
theorem first31 {lo hi : ℕ} (a : Vec) (large : 16934400<(candidates lo hi).card)
    (good : uniformScore 4 (a 4) ≤ 23/392) {j : Fin 5} (other : 4 ≠ j) :
    intervalScore lo hi 4 (a 4) < intervalScore lo hi j (a j) := by
  apply three a large _ other
  intro i hi
  have cases : i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl
  · exact good.trans ((by norm_num : (23:ℝ)/392 ≤ 17/242).trans (bounds a).2.2.1)
  · exact good.trans (bounds a).2.2.2.1
  · exact le_rfl

end PrimeFactors.PascalThreeChoice
