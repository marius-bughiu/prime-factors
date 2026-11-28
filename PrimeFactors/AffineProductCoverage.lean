import PrimeFactors.AffineProductPopulation
import PrimeFactors.WeightedEndpointOtherAllocations
import PrimeFactors.ChebyshevPrimeSample

/-!
# Coverage of affine predictions for full-width semiprimes

A predictor reads the full product N and returns a real value αN+β. A
finite collection of such predictors may be selected or reordered using N.
We count the pairs whose true weighted sum lies within the specified radius
of at least one prediction. A second count covers all four proper allocations
in the multiplier-six square test. The all-pairs estimates are unconditional.
-/

namespace PrimeFactors.AffineProductCoverage
open Finset MixedPrefixSample FixedRatioPublicEdge
open scoped Classical
set_option exponentiation.threshold 8192
attribute [local irreducible] eligible sample ordered primes

noncomputable def fitted (a b : ℕ) (α β : ℝ) (R : ℕ) := eligible.filter fun z =>
  |a*(z.1:ℝ)+b*z.2-(α*((z.1:ℝ)*z.2)+β)|≤R

/-- The product may choose from the specified collection by any rule. -/
noncomputable def menu {ι : Type*} (I : Finset ι) (a b : ℕ) (α β : ι→ℝ) (R : ℕ) :=
  I.biUnion fun i => fitted a b (α i) (β i) R

/-- A single line with no restriction on its real slope or intercept. -/
theorem single (a b : ℕ) (bp : 0<b) (α β : ℝ) (R : ℕ) :
    (fitted a b α β R).card ≤ (2+5688*R)*U := by
  have box (z) (m : z∈fitted a b α β R) : z.1<U ∧ z.2<U := by
    have el := (mem_filter.mp m).1
    rw [eligible,sample,mem_filter] at el
    obtain ⟨pm,qm,_⟩ := mem_ordered.mp el.1
    rw [primes,mem_filter,mem_Ico] at pm qm
    exact ⟨pm.1.2,qm.1.2⟩
  have fit := AffineProductPopulation.predict (fitted a b α β R) (by decide +kernel : 1≤U)
    a b α R (fun _ => β) (by exact_mod_cast bp) (Nat.cast_nonneg R) box (fun _ m => (mem_filter.mp m).2)
  have log : 1+Real.log (U:ℝ) ≤ 711 := by
    rw [show (U:ℝ)=(2:ℝ)^1024 by norm_num [U],Real.log_pow]
    norm_num1
    linarith only [Real.log_two_lt_d9]
  have cost := mul_le_mul_of_nonneg_left log (by positivity : 0≤8*(R:ℝ))
  have result : ((fitted a b α β R).card:ℝ) ≤ (2+5688*(R:ℝ))*U := by
    apply fit.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg U)
    linarith only [cost]
  exact_mod_cast result

theorem menu_bound {ι : Type*} (I : Finset ι) (a b : ℕ) (bp : 0<b) (α β : ι→ℝ) (R : ℕ) :
    (menu I a b α β R).card ≤ I.card*((2+5688*R)*U) := calc
  _ ≤ ∑ i∈I, (fitted a b (α i) (β i) R).card := card_biUnion_le
  _ ≤ ∑ _i∈I, (2+5688*R)*U := sum_le_sum (fun i _ => single a b bp (α i) (β i) R)
  _ = _ := by simp

/-- Convert an absolute numerator to a fraction of all eligible prime pairs. -/
theorem all_pairs_fraction {S : Finset (ℕ×ℕ)} {C k : ℕ} (cap : S.card≤C)
    (limit : 21000000*(2^k*C)≤2^2046) : 2^k*S.card < eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans_lt (limit.trans_lt ChebyshevPrimeSample.eligible_count)

/-- The three error budgets allow a one-unit prediction, a trillion-scale
interval, or an interval whose radius itself has 961 binary digits. -/
theorem single_fractions (a b : ℕ) (bp : 0<b) (α β : ℝ) :
    2^985*(fitted a b α β 1).card < eligible.card ∧
    2^945*(fitted a b α β (2^40)).card < eligible.card ∧
    2^25*(fitted a b α β (2^960)).card < eligible.card :=
  ⟨all_pairs_fraction (single a b bp α β _) (by decide +kernel),
   all_pairs_fraction (single a b bp α β _) (by decide +kernel),
   all_pairs_fraction (single a b bp α β _) (by decide +kernel)⟩

/-- A proper square split represented by coordinates x*y=6pq and a
nontrivial gcd. The sum x+y lies within radius R of an allowed real predictor. -/
noncomputable def proper {ι : Type*} (I : Finset ι) (α β : ι→ℝ) (R : ℕ) := eligible.filter fun z =>
  ∃ i∈I, ∃ x y : ℕ, x*y=6*(z.1*z.2) ∧ 1<(z.1*z.2).gcd x ∧ (z.1*z.2).gcd x<z.1*z.2 ∧
    |(x:ℝ)+y-(α i*((z.1:ℝ)*z.2)+β i)|≤R

theorem proper_bound {ι : Type*} (I : Finset ι) (α β : ι→ℝ) (R : ℕ) :
    (proper I α β R).card≤4*(I.card*((2+5688*R)*U)) := by
  let A (a b : ℕ) := menu I a b α β R
  have sub : proper I α β R⊆((A 3 2∪A 2 3)∪A 6 1)∪A 1 6 := by
    rintro ⟨p,q⟩ h
    obtain ⟨el,i,im,x,y,prod,nt,prop,fit⟩ := mem_filter.mp h
    have old := el
    rw [eligible,sample,mem_filter] at old
    obtain ⟨pm,qm,ne,_⟩ := mem_ordered.mp old.1
    rw [primes,mem_filter] at pm qm
    have hit {a b : ℕ} (eq : x+y=a*p+b*q) : (p,q)∈A a b := by
      refine mem_biUnion.mpr ⟨i,im,mem_filter.mpr ⟨el,?_⟩⟩
      have r : (x:ℝ)+y=(a:ℝ)*p+b*q := by exact_mod_cast eq
      change |(x:ℝ)+y-(α i*((p:ℝ)*q)+β i)|≤R at fit
      rwa [r] at fit
    rcases WeightedEndpointOtherAllocations.proper_allocations pm.2 qm.2 ne prod nt prop with lt|⟨a,b,other,lt⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hit lt)))
    rcases other with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hit lt)))
    · exact mem_union_left _ (mem_union_right _ (hit lt))
    · exact mem_union_right _ (hit lt)
  have u1 := card_union_le (A 3 2) (A 2 3)
  have u2 := card_union_le (A 3 2∪A 2 3) (A 6 1)
  have u3 := card_union_le ((A 3 2∪A 2 3)∪A 6 1) (A 1 6)
  have cap (a b : ℕ) (pos : 0<b) : (A a b).card≤I.card*((2+5688*R)*U) := menu_bound I a b pos α β R
  linarith only [card_le_card sub,u1,u2,u3,cap 3 2 (by decide),cap 2 3 (by decide),
    cap 6 1 (by decide),cap 1 6 (by decide)]

/-- The line selected for N can be any one of 2^40 common lines and the
search can test every label within 2^40 of its value. All proper splits count. -/
theorem proper_fraction {ι : Type*} (I : Finset ι) (budget : I.card≤2^40) (α β : ι→ℝ) :
    2^903*(proper I α β (2^40)).card < eligible.card := by
  have bound := (proper_bound I α β (2^40)).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ budget))
  exact all_pairs_fraction bound (by decide +kernel)

/-- Conditional frequency for a single genuine weighted sum among the subset
of eligible products in the two-cutoff window. -/
theorem window_fraction (a b : ℕ) (bp : 0<b) (α β : ℝ)
    (est : FixedRatioEdgeDenominator.FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^463*((fitted a b α β 1) ∩ FixedRatioEdgeDenominator.inputs).card < FixedRatioEdgeDenominator.inputs.card := by
  have cap := (card_le_card (inter_subset_left (s₁:=fitted a b α β 1) (s₂:=FixedRatioEdgeDenominator.inputs))).trans (single a b bp α β 1)
  exact ((Nat.mul_le_mul_left _ cap).trans (by decide +kernel :
    2^463*((2+5688*1)*U)≤2^1500)).trans_lt (FixedRatioEdgeDenominator.population_of_finite est table)

end PrimeFactors.AffineProductCoverage
