import PrimeFactors.ChebyshevRareShortRepeats
import PrimeFactors.ChebyshevMixedTrace

/-! Seed counts for repeats within one Chebyshev walk and between distinct
degree products at the endpoints of two walks. Both counts quantify over
the possible words separately for each seed. -/
namespace PrimeFactors.ChebyshevMixedSeedCount

open Finset ChebyshevMixedTrace
open scoped Classical

private theorem subset_of_lift {p e f : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (reduce : ∀ x ∈ S, ∀ z : (AlgebraicClosure (ZMod p))ˣ,
      algebraMap (ZMod p) _ x = TraceFoldedRight.trace 1 z →
        (orderOf z ∣ p-1 → orderOf z ∣ e) ∧ (orderOf z ∣ p+1 → orderOf z ∣ f)) :
    S ⊆ ChebyshevRareShortRepeats.envelope p e f := by
  intro x hx
  obtain ⟨z,tr,ord⟩ := ChebyshevTailBound.lift_order x
  obtain ⟨minus, plus⟩ := reduce x hx z tr
  exact ChebyshevRareShortRepeats.mem_envelope.mpr ⟨z,tr,ord.imp minus plus⟩

private theorem count_subset {p a b : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} (oddPrime : 2<p)
    (first : a.Prime) (second : b.Prime) (la : 3<a) (lb : 3<b) (ad : a∣p-1) (bd : b∣p+1)
    (sub : S ⊆ ChebyshevRareShortRepeats.envelope p ((p-1)/a) ((p+1)/b)) :
    2*S.card ≤ (p-1)/a+(p+1)/b :=
  (Nat.mul_le_mul_left 2 (card_le_card sub)).trans (ChebyshevRareShortRepeats.envelope_twice
    oddPrime (first.odd_of_ne_two (by omega)) (second.odd_of_ne_two (by omega)) ad bd)

/-- A seed is counted once if at least one choice of moves repeats along its
own walk through time `T`. Different seeds can use different words. -/
noncomputable def seeds (p T : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter (MixedRepeat T)

theorem mem_seeds {p T : ℕ} [Fact p.Prime] {x : ZMod p} :
    x ∈ seeds p T ↔ MixedRepeat T x := by simp [seeds]

/-- The order restriction holds for the whole union of successful walks. -/
theorem subset_envelope {p T a b : ℕ} [Fact p.Prime]
    (minus : Obstruction (p-1) a T) (plus : Obstruction (p+1) b T) :
    seeds p T ⊆ ChebyshevRareShortRepeats.envelope p ((p-1)/a) ((p+1)/b) := by
  apply subset_of_lift
  intro x hx z tr
  have rep := map_repeat (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (mem_seeds.mp hx)
  rw [tr] at rep
  exact ⟨fun d => reduced_order minus d rep,fun d => reduced_order plus d rep⟩

/-- The reciprocal-trace bound applies to the existential choice of a word
at each seed without any factor counting the possible schedules. -/
theorem local_twice {p T a b : ℕ} [Fact p.Prime] (oddPrime : 2<p)
    (minus : Obstruction (p-1) a T) (plus : Obstruction (p+1) b T) :
    2*(seeds p T).card ≤ (p-1)/a+(p+1)/b :=
  count_subset oddPrime minus.prime plus.prime minus.large plus.large minus.divides plus.divides
    (subset_envelope minus plus)

/-- Product seeds for which some walk repeats locally on at least one side. -/
noncomputable def crtSeeds {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ) :
    Finset (ZMod (p*q)) := ChebyshevRareShortRepeats.crtUnion cop (seeds p T) (seeds q T)

theorem mem_crtSeeds {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ)
    (x : ZMod (p*q)) : x ∈ crtSeeds cop T ↔
    MixedRepeat T (ZMod.chineseRemainder cop x).1 ∨ MixedRepeat T (ZMod.chineseRemainder cop x).2 := by
  simp only [crtSeeds,ChebyshevRareShortRepeats.mem_crtUnion,mem_seeds]

theorem crt_exact {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ) :
    (crtSeeds cop T).card + (seeds p T).card*(seeds q T).card =
      (seeds p T).card*q+p*(seeds q T).card := ChebyshevRareShortRepeats.crtUnion_exact cop _ _

theorem crt_twice {p q T a b c d : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (pOdd : 2<p) (qOdd : 2<q) (pMinus : Obstruction (p-1) a T) (pPlus : Obstruction (p+1) b T)
    (qMinus : Obstruction (q-1) c T) (qPlus : Obstruction (q+1) d T) :
    2*(crtSeeds cop T).card ≤ ((p-1)/a+(p+1)/b)*q+p*((q-1)/c+(q+1)/d) :=
  ChebyshevRareShortRepeats.crtUnion_twice cop (local_twice pOdd pMinus pPlus) (local_twice qOdd qMinus qPlus)

/-- A seed is counted once if any two words of length through `T` with
*different degree products* have the same endpoint. -/
noncomputable def branchSeeds (p T : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter (BranchRepeat T)

theorem mem_branchSeeds {p T : ℕ} [Fact p.Prime] {x : ZMod p} :
    x ∈ branchSeeds p T ↔ BranchRepeat T x := by simp [branchSeeds]

/-- The same reduced root groups cover all eligible cross-branch comparisons. -/
theorem branch_subset_envelope {p T a b : ℕ} [Fact p.Prime]
    (minus : BranchObstruction (p-1) a T) (plus : BranchObstruction (p+1) b T) :
    branchSeeds p T ⊆ ChebyshevRareShortRepeats.envelope p ((p-1)/a) ((p+1)/b) := by
  apply subset_of_lift
  intro x hx z tr
  have rep := map_branch_repeat (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (mem_branchSeeds.mp hx)
  rw [tr] at rep
  exact ⟨fun d => branch_reduced_order minus d rep,fun d => branch_reduced_order plus d rep⟩

theorem branch_local_twice {p T a b : ℕ} [Fact p.Prime] (oddPrime : 2<p)
    (minus : BranchObstruction (p-1) a T) (plus : BranchObstruction (p+1) b T) :
    2*(branchSeeds p T).card ≤ (p-1)/a+(p+1)/b :=
  count_subset oddPrime minus.prime plus.prime minus.large plus.large minus.divides plus.divides
    (branch_subset_envelope minus plus)

/-- A seed of the product is covered whenever either coordinate admits a
collision between two distinct degree products at depths through `T`. -/
noncomputable def branchCrtSeeds {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ) :
    Finset (ZMod (p*q)) := ChebyshevRareShortRepeats.crtUnion cop (branchSeeds p T) (branchSeeds q T)

theorem mem_branchCrtSeeds {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ)
    (x : ZMod (p*q)) : x ∈ branchCrtSeeds cop T ↔
    BranchRepeat T (ZMod.chineseRemainder cop x).1 ∨ BranchRepeat T (ZMod.chineseRemainder cop x).2 := by
  simp only [branchCrtSeeds,ChebyshevRareShortRepeats.mem_crtUnion,mem_branchSeeds]

theorem branch_crt_exact {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ) :
    (branchCrtSeeds cop T).card + (branchSeeds p T).card*(branchSeeds q T).card =
      (branchSeeds p T).card*q+p*(branchSeeds q T).card := ChebyshevRareShortRepeats.crtUnion_exact cop _ _

theorem branch_crt_twice {p q T a b c d : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (pOdd : 2<p) (qOdd : 2<q) (pMinus : BranchObstruction (p-1) a T) (pPlus : BranchObstruction (p+1) b T)
    (qMinus : BranchObstruction (q-1) c T) (qPlus : BranchObstruction (q+1) d T) :
    2*(branchCrtSeeds cop T).card ≤ ((p-1)/a+(p+1)/b)*q+p*((q-1)/c+(q+1)/d) :=
  ChebyshevRareShortRepeats.crtUnion_twice cop (branch_local_twice pOdd pMinus pPlus)
    (branch_local_twice qOdd qMinus qPlus)

end PrimeFactors.ChebyshevMixedSeedCount
