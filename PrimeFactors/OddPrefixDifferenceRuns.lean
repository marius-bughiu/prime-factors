import PrimeFactors.OddPrimePrefixRecovery

/-! # Runs of zeros in an interval with a finite-difference recurrence -/

namespace PrimeFactors.OddPrefixDifferenceRuns
open Finset OddPrefixShiftKernel

/-- Apply forward differences at each of the listed positive steps. -/
def differences : List ℕ → (ℕ → Bit) → ℕ → Bit
  | [], f, j => f j
  | a::s, f, j => differences s f (j+a)+differences s f j

private theorem local_zero (s : List ℕ) (f : ℕ→Bit) (j : ℕ)
    (zero : ∀ i, j ≤ i → i ≤ j+s.sum → f i = 0) : differences s f j = 0 := by
  induction s generalizing j with
  | nil => exact zero j (by omega) (by simp)
  | cons a s ih =>
    simp only [differences,List.sum_cons] at *
    rw [ih (j+a) (fun i l r=>zero i (by omega) (by omega)),
        ih j (fun i l r=>zero i l (by omega)), add_zero]

private theorem left_edge (s : List ℕ) (pos : ∀i ∈ s, 0 < i) (f : ℕ→Bit) (j : ℕ)
    (zero : ∀ i, j < i → i ≤ j+s.sum → f i = 0) : differences s f j = f j := by
  induction s generalizing j with
  | nil => rfl
  | cons a s ih =>
    have ap : 0 < a := pos a (by simp)
    simp only [differences,List.sum_cons] at *
    rw [local_zero s f (j+a) (fun i l r=>zero i (by omega) (by omega)),zero_add]
    exact ih (fun i hi=>pos i (by simp [hi])) j (fun i l r=>zero i l (by omega))

private theorem right_edge (s : List ℕ) (pos : ∀i ∈ s, 0 < i) (f : ℕ→Bit) (j : ℕ)
    (zero : ∀ i, j ≤ i → i < j+s.sum → f i = 0) : differences s f j = f (j+s.sum) := by
  induction s generalizing j with
  | nil => simp [differences]
  | cons a s ih =>
    have ap : 0 < a := pos a (by simp)
    simp only [differences,List.sum_cons] at *
    rw [local_zero s f j (fun i l r=>zero i l (by omega)),add_zero]
    rw [ih (fun i hi=>pos i (by simp [hi])) (j+a) (fun i l r=>zero i (by omega) (by omega))]
    congr 1; omega

/-- Every block of length `s.sum` in the interval meets the support of a
nonzero solution. The recurrence determines either end from the other sites. -/
theorem hit (s : List ℕ) (pos : ∀i ∈ s, 0 < i) (f : ℕ→Bit) {l start : ℕ}
    (law : ∀ j, 0 < j → j+s.sum < l → differences s f j = 0)
    (nz : ∃i, 0 < i ∧ i < l ∧ f i ≠ 0)
    (lo : 0 < start) (hi : start+s.sum ≤ l) :
    ∃i, start ≤ i ∧ i < start+s.sum ∧ f i ≠ 0 := by
  classical
  by_contra! empty
  obtain ⟨i,ip,il,fi⟩:=nz
  by_cases left : i < start
  · let T := (Ico 1 start).filter (fun k=>f k ≠ 0)
    have mem : i ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨ip,left⟩,fi⟩
    let x := T.max' ⟨i,mem⟩
    have xin : x ∈ T := max'_mem ..
    obtain ⟨⟨xp,xs⟩,fx⟩ := (mem_filter.mp xin).imp_left mem_Ico.mp
    apply fx
    rw [←left_edge s pos f x,law x xp (by omega)]
    intro k kx ks
    by_cases small : k < start
    · by_contra ne
      have kin : k ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,small⟩,ne⟩
      have := le_max' T k kin
      omega
    · exact empty k (by omega) (by omega)
  · have far : start+s.sum ≤ i := by by_contra! z; exact fi (empty i (by omega) z)
    let T := (Ico (start+s.sum) l).filter (fun k=>f k ≠ 0)
    have mem : i ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨far,il⟩,fi⟩
    let x := T.min' ⟨i,mem⟩
    have xin : x ∈ T := min'_mem ..
    obtain ⟨⟨xs,xl⟩,fx⟩ := (mem_filter.mp xin).imp_left mem_Ico.mp
    let j:=x-s.sum
    have edge : j+s.sum = x := by dsimp [j]; omega
    apply fx
    rw [←edge,←right_edge s pos f j,law j (by omega) (by omega)]
    intro k jk kx
    by_cases small : k < start+s.sum
    · exact empty k (by omega) small
    · by_contra ne
      have kin : k ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,ne⟩
      have := min'_le T k kin
      omega

end PrimeFactors.OddPrefixDifferenceRuns
