import PrimeFactors.TiltedNested

/-! Scoring reflected rows. Supply the digits in the chosen order, for
example decreasing prime order. A digit can include both its prime and
its residue. The score sees only public membership tests. -/
namespace PrimeFactors.TiltedPivotScores
open Finset

variable {α : Type*}

/-- Use this predicate on prime labels to allow reflection at 3 modulo 4. -/
def eligiblePrime (p : ℕ) : Bool := decide (p % 4 = 3)

/-- Ordinary misses after the first successful square test. -/
def misses (ordinary : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => if ordinary x then misses ordinary xs else 1 + misses ordinary xs

/-- The public rule tries a square test at eligible digits until one
succeeds. It does not know which coordinates of a row have failed. -/
def score (eligible square ordinary : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs =>
    if eligible x then
      if square x then misses ordinary xs else 1 + score eligible square ordinary xs
    else
      if ordinary x then score eligible square ordinary xs else 1 + score eligible square ordinary xs

/-- Only the first eligible nonfailed coordinate has to be a square.
With no such coordinate this condition is vacuous. -/
def reflected (eligible square failed : α → Bool) : List α → Prop
  | [] => True
  | x :: xs =>
    if eligible x && !failed x then square x = true else reflected eligible square failed xs

variable {eligible square ordinary failed : α → Bool} {xs : List α}

theorem misses_le_failures (usable : ∀ x ∈ xs, failed x = false → ordinary x = true) :
    misses ordinary xs ≤ (xs.filter failed).length := by
  induction xs with
  | nil => simp [misses]
  | cons x xs ih =>
    have tail := ih (fun y hy => usable y (List.mem_cons_of_mem _ hy))
    have head := usable x List.mem_cons_self
    cases hx : failed x <;> cases ho : ordinary x <;>
      simp [misses,List.filter_cons,hx,ho] at head ⊢ <;> omega

/-- On every tuple the reflected score is at least the old score. The
square image need only be contained in the ordinary image at eligible digits. -/
theorem misses_le_score
    (included : ∀ x ∈ xs, eligible x = true → square x = true → ordinary x = true) :
    misses ordinary xs ≤ score eligible square ordinary xs := by
  induction xs with
  | nil => simp [misses,score]
  | cons x xs ih =>
    have tail := ih (fun y hy => included y (List.mem_cons_of_mem _ hy))
    have head := included x List.mem_cons_self
    cases he : eligible x <;> cases hs : square x <;> cases ho : ordinary x <;>
      simp [misses,score,he,hs,ho] at head ⊢ <;> omega

/-- A failed digit may itself be square. In this case the public scan
stops early and only the ordinary bound on the suffix is needed. -/
theorem score_le_failures
    (usable : ∀ x ∈ xs, failed x = false → ordinary x = true)
    (pivot : reflected eligible square failed xs) :
    score eligible square ordinary xs ≤ (xs.filter failed).length := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    have tail (y : α) (hy : y ∈ xs) := usable y (List.mem_cons_of_mem _ hy)
    have old := misses_le_failures tail
    have head := usable x List.mem_cons_self
    specialize ih tail
    rw [reflected] at pivot
    cases he : eligible x <;> cases hf : failed x <;> cases hs : square x <;>
      cases ho : ordinary x <;>
      simp [score,List.filter_cons,he,hf,hs,ho] at head pivot ⊢ <;>
      (first | omega | have recBound := ih pivot; omega)

/-- Coverage for the same nested table with the new public score. -/
theorem cover {M T u : ℕ} {digits : ℕ → List α} {width chunks : ℕ → ℕ}
    (mp : 0 < M) (span : u < T*M)
    (usable : ∀ x ∈ digits (u%M), failed x = false → ordinary x = true)
    (pivot : reflected eligible square failed (digits (u%M)))
    (nested : Antitone width)
    (capacity : T ≤ chunks ((digits (u%M)).filter failed).length *
      width ((digits (u%M)).filter failed).length) :
    ∃ i < chunks ((digits (u%M)).filter failed).length,
      ∃ y ∈ TiltedNested.table M (fun a => score eligible square ordinary (digits a)) width,
        u = y + M*(i*width ((digits (u%M)).filter failed).length) :=
  TiltedNested.cover mp span (score_le_failures usable pivot) nested capacity

section Shells

variable [DecidableEq α] {R : Type*} [CommSemiring R]

/-- Every independent choice of one digit from each local alphabet. -/
noncomputable def words : List (Finset α) → Finset (List α)
  | [] => {[]}
  | s :: ss => (s ×ˢ words ss).image fun pair => pair.1 :: pair.2

/-- Evaluate at X in ℕ[X] to count tuples at each exact score. -/
noncomputable def series (z : R) (f : List α → ℕ) (ss : List (Finset α)) : R :=
  ∑ w ∈ words ss, z^(f w)

@[simp] theorem series_nil (z : R) (f : List α → ℕ) (zero : f [] = 0) : series z f [] = 1 := by
  simp [series,words,zero]

private theorem step (z : R) (s : Finset α) (ss : List (Finset α))
    (ok : α → Bool) (f hit miss : List α → ℕ)
    (rule : ∀ x ∈ s, ∀ xs, f (x :: xs) = if ok x then hit xs else 1 + miss xs) :
    series z f (s :: ss) =
      ((s.filter (fun x => ok x = true)).card : R) * series z hit ss +
      ((s.filter (fun x => ok x ≠ true)).card : R) * (z * series z miss ss) := by
  have inj : Function.Injective (fun y : α × List α => y.1 :: y.2) := by
    rintro ⟨x,xs⟩ ⟨y,ys⟩ eq
    simpa only [List.cons.injEq,Prod.mk.injEq] using eq
  unfold series
  rw [words, sum_image inj.injOn, sum_product]
  rw [← sum_filter_add_sum_filter_not s (fun x => ok x = true)]
  congr 1
  · rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    obtain ⟨mem,pass⟩ := mem_filter.mp hx
    simp only [rule x mem, if_pos pass]
  · rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    obtain ⟨mem,fail⟩ := mem_filter.mp hx
    simp only [rule x mem, if_neg fail, pow_add, pow_one, mul_sum]

/-- Ordinary suffix polynomial. -/
theorem ordinary_step (z : R) (s : Finset α) (ss : List (Finset α)) (ordinary : α → Bool) :
    series z (misses ordinary) (s :: ss) =
      ((s.filter (fun x => ordinary x = true)).card : R) * series z (misses ordinary) ss +
      ((s.filter (fun x => ordinary x ≠ true)).card : R) * (z * series z (misses ordinary) ss) :=
  step z s ss ordinary _ _ _ (by intros; rw [misses])

/-- At a 3 modulo 4 prime, square digits switch to the ordinary suffix
polynomial. All other digits pay one and continue looking. -/
theorem eligible_step (z : R) (s : Finset α) (ss : List (Finset α))
    (active : ∀ x ∈ s, eligible x = true) (square ordinary : α → Bool) :
    series z (score eligible square ordinary) (s :: ss) =
      ((s.filter (fun x => square x = true)).card : R) * series z (misses ordinary) ss +
      ((s.filter (fun x => square x ≠ true)).card : R) *
        (z * series z (score eligible square ordinary) ss) :=
  step z s ss square _ _ _ (by intro x hx xs; rw [score, if_pos (active x hx)])

/-- Other primes use ordinary membership and never switch modes. -/
theorem inactive_step (z : R) (s : Finset α) (ss : List (Finset α))
    (inactive : ∀ x ∈ s, eligible x = false) (square ordinary : α → Bool) :
    series z (score eligible square ordinary) (s :: ss) =
      ((s.filter (fun x => ordinary x = true)).card : R) * series z (score eligible square ordinary) ss +
      ((s.filter (fun x => ordinary x ≠ true)).card : R) *
        (z * series z (score eligible square ordinary) ss) :=
  step z s ss ordinary _ _ _ (by intro x hx xs; simp only [score, inactive x hx, Bool.false_eq_true, if_false])

end Shells

end PrimeFactors.TiltedPivotScores
