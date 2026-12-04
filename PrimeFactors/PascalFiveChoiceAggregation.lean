import PrimeFactors.PascalFiveClassChooser

/-! Exact maximum-score aggregation for the five-prime Pascal chooser.
Sublevel sets factor over the local unit groups. Adjacent integer thresholds
therefore count the product classes attaining a given score. -/
namespace PrimeFactors.PascalFiveChoiceAggregation

open Finset PascalReadingCurve PascalFiveClassChooser

noncomputable def score (i : Fin 5) (v : Local i) : ℕ :=
  (singles (v : ZMod (prime i))).card * (5322240/(prime i-1))

private theorem exists_winner (a : Vec) : ∃ i : Fin 5, ∀ j, score j (a j)≤score i (a i) := by
  obtain ⟨i,_,top⟩ := univ.exists_max_image (fun j => score j (a j)) univ_nonempty
  exact ⟨i,fun j=>top j (mem_univ _)⟩

noncomputable def winner (a : Vec) : Fin 5 := (exists_winner a).choose

noncomputable def best (a : Vec) : ℕ := score (winner a) (a (winner a))

theorem le_best (a : Vec) (i : Fin 5) : score i (a i)≤best a :=
  (exists_winner a).choose_spec i

theorem optimal (pick : Vec → Fin 5) : (hits pick).card≤(hits winner).card := by
  rw [card_hits,card_hits]
  exact sum_le_sum (fun a _ => le_best a (pick a))

noncomputable def cuts : Finset ℕ := univ.biUnion (fun i : Fin 5 =>
  (range (prime i)).image (fun u => u*(5322240/(prime i-1))))

noncomputable def low (i : Fin 5) (t : ℕ) : ℕ :=
  (univ.filter (fun v : Local i => score i v≤t)).card

theorem best_mem (a : Vec) : best a ∈ cuts := by
  let i := winner a
  let S := singles (a i : ZMod (prime i))
  have small := card_le_univ S
  rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : (prime i).Prime)] at small
  have pos := (Fact.out : (prime i).Prime).pos
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨S.card,mem_range.mpr (by omega),rfl⟩⟩

/-- All five local scores lie below the common threshold if and only if
the maximum does. Each local count then contributes one independent factor. -/
theorem sublevel (t : ℕ) :
    (univ.filter (fun a : Vec => best a≤t)).card = ∏ i,low i t := by
  classical
  have same : univ.filter (fun a : Vec => best a≤t) =
      Fintype.piFinset (fun i => univ.filter (fun v : Local i => score i v≤t)) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun h i => (le_best a i).trans h,fun h => h (winner a)⟩
  rw [same,Fintype.card_piFinset]
  rfl

theorem at_threshold {t : ℕ} (pos : 0<t) :
    (univ.filter (fun a : Vec => best a=t)).card = (∏ i,low i t)-(∏ i,low i (t-1)) := by
  classical
  have sub : univ.filter (fun a : Vec => best a≤t-1) ⊆ univ.filter (fun a : Vec => best a≤t) :=
    fun a h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans (Nat.sub_le _ _)⟩
  have cut : univ.filter (fun a : Vec => best a=t) =
      univ.filter (fun a : Vec => best a≤t) \ univ.filter (fun a : Vec => best a≤t-1) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    omega
  rw [cut,card_sdiff sub,sublevel,sublevel]

private theorem weighted_levels {A : Type*} [Fintype A] (f : A → ℕ) (levels : Finset ℕ)
    (cdf : ℕ → ℕ) (inside : ∀ a, f a∈levels)
    (freq : ∀ t, 0<t → (univ.filter (fun a : A => f a=t)).card=cdf t-cdf (t-1)) :
    (∑ a, f a)=∑ t∈levels,t*(cdf t-cdf (t-1)) := by
  classical
  have maps : Set.MapsTo f (univ : Finset A) levels := fun a _ => inside a
  have grouped := sum_fiberwise_of_maps_to' maps (fun t : ℕ => t)
  calc
    _ = ∑ t ∈ levels, (univ.filter (fun a : A => f a=t)).card*t := by
      simpa only [sum_const,nsmul_eq_mul] using grouped.symm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rcases Nat.eq_zero_or_pos t with rfl|pos
      · simp
      · rw [freq t pos,Nat.mul_comm]

/-- Success count for one optimally selected reading. Ties give the same
score. The contribution at zero vanishes independently of its frequency. -/
theorem aggregate :
    (hits winner).card = ∑ t ∈ cuts, t*((∏ i,low i t)-(∏ i,low i (t-1))) :=
  (card_hits winner).trans (weighted_levels best cuts (fun t => ∏ i,low i t)
    best_mem (fun _ h => at_threshold h))

end PrimeFactors.PascalFiveChoiceAggregation
