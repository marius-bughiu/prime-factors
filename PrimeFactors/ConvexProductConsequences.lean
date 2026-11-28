import PrimeFactors.ConvexProductPrediction

/-!
# Several convex predictions and the proper allocations of 6pq

A product may select a member of any common finite family of differentiable
convex or concave functions. The union bound charges its full cardinality.
For a single scalar prediction and unit error, the four possible proper
allocations of 6pq together reach fewer than one in 2^469 eligible pairs.
-/

namespace PrimeFactors.ConvexProductPrediction
open Finset CurvedProductPrediction
open MixedPrefixSample (eligible primes sample mem_ordered)
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible sample primes MixedPrefixSample.ordered hits properHits

/-- A product-dependent choice among a fixed family of convex/concave functions.
Includes piecewise selection on public product intervals. No order restriction
on the selector is needed. -/
theorem family {ι : Type*} (I : Finset ι) (F : ι→ℝ→ℝ)
    (df : ∀ i∈I,DifferentiableOn ℝ (F i) domain)
    (shape : ∀ i∈I,ConvexOn ℝ domain (F i) ∨ ConcaveOn ℝ domain (F i))
    (a b R : ℕ) (bp : 0<b) :
    (I.biUnion (fun i => hits (F i) a b R)).card ≤
      I.card*((b+2)*2^510*((2+5688*(R+1))*U)+2*(U*(2*R+1))) := calc
  _ ≤ ∑ i∈I,(hits (F i) a b R).card := card_biUnion_le
  _ ≤ ∑ _i∈I,((b+2)*2^510*((2+5688*(R+1))*U)+2*(U*(2*R+1))) :=
    sum_le_sum (fun i im => population (F i) (df i im) (shape i im) a b R bp)
  _ = _ := by simp

/-- The same unrestricted convex/concave scalar predictor for all four proper
allocations in 6pq. -/
theorem proper_fraction (F : ℝ→ℝ) (df : DifferentiableOn ℝ F domain)
    (shape : ConvexOn ℝ domain F ∨ ConcaveOn ℝ domain F) :
    2^469*(properHits F 1).card<eligible.card := by
  let A (a b : ℕ) := hits F a b 1
  have sub : properHits F 1⊆((A 3 2∪A 2 3)∪A 6 1)∪A 1 6 := by
    rintro ⟨p,q⟩ h
    rw [properHits,mem_filter] at h
    obtain ⟨el,x,y,prod,nt,pr,fit⟩ := h
    have old := el
    rw [eligible,sample,mem_filter] at old
    obtain ⟨pm,qm,ne,_⟩ := mem_ordered.mp old.1
    rw [primes,mem_filter] at pm qm
    have target {a b : ℕ} (eq : x+y=a*p+b*q) : (p,q)∈A a b := by
      change (p,q)∈hits F a b 1
      rw [hits,mem_filter]
      refine ⟨el,?_⟩
      have eq' : (x:ℝ)+y=(a:ℝ)*p+b*q := by exact_mod_cast eq
      change |(x:ℝ)+y-F ((p:ℝ)*q)|≤(1:ℕ) at fit
      rwa [eq'] at fit
    rcases WeightedEndpointOtherAllocations.proper_allocations pm.2 qm.2 ne prod nt pr with eq|⟨a,b,alt,eq⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (target eq)))
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (target eq)))
    · exact mem_union_left _ (mem_union_right _ (target eq))
    · exact mem_union_right _ (target eq)
  let cap (b : ℕ) := (b+2)*2^510*((2+5688*(1+1))*U)+2*(U*(2*1+1))
  have bound (a b : ℕ) (bp : 0<b) : (A a b).card≤cap b := population F df shape a b 1 bp
  have one := card_union_le (A 3 2) (A 2 3)
  have two := card_union_le (A 3 2 ∪ A 2 3) (A 6 1)
  have three := card_union_le (A 3 2 ∪ A 2 3 ∪ A 6 1) (A 1 6)
  have pool := (card_le_card sub).trans (three.trans (Nat.add_le_add_right
    (two.trans (Nat.add_le_add_right one _)) _))
  have total := pool.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (bound 3 2 (by decide)) (bound 2 3 (by decide))) (bound 6 1 (by decide))) (bound 1 6 (by decide)))
  exact AffineProductCoverage.all_pairs_fraction total (by decide +kernel)

end PrimeFactors.ConvexProductPrediction
