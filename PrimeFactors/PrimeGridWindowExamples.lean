import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Small semiprimes agreeing with a product window and a chosen remainder

The population consists of 16-bit products of two distinct 8-bit primes.
The inputs were selected by enumerating that entire population and looking
for nearby centers with different outcomes. All windows are strict on both
sides. Witnesses are counted by their integer products.
-/
namespace PrimeFactors.PrimeGridWindowExamples
open Finset

/-- Ordered factor certificate for the 8-bit analogue of the full-width population. -/
abbrev Eligible (n p q : ℕ) : Prop :=
  128≤p ∧ p<q ∧ q<256 ∧ p.Prime ∧ q.Prime ∧ 32768≤n ∧ p*q=n

private noncomputable def primes : Finset ℕ :=
  {131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251}

private theorem prime_table : (Ico 128 256).filter Nat.Prime=primes := by decide +kernel

private noncomputable def pairs := (primes ×ˢ primes).filter fun z => z.1<z.2 ∧ 32768≤z.1*z.2

/-- Exact list of products passing both the centered window and the congruence. -/
noncomputable def survivors (N W m : ℕ) : Finset ℕ :=
  ((pairs.filter fun z => Nat.dist (z.1*z.2) N<W ∧ (z.1*z.2)%m=N%m).image
    fun z => z.1*z.2)

theorem mem_survivors {N W m n : ℕ} : n∈survivors N W m ↔
    (∃ p q, Eligible n p q) ∧ Nat.dist n N<W ∧ n%m=N%m := by
  have table {u : ℕ} : u∈primes ↔ (128≤u ∧ u<256) ∧ u.Prime := by
    rw [←prime_table,mem_filter,mem_Ico]
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨both,other⟩ := mem_filter.mp hm
    obtain ⟨pr,lt,full⟩ := mem_filter.mp both
    obtain ⟨pm,qm⟩ := mem_product.mp pr
    exact ⟨⟨p,q,(table.mp pm).1.1,lt,(table.mp qm).1.2,(table.mp pm).2,
      (table.mp qm).2,full,rfl⟩,other⟩
  · rintro ⟨⟨p,q,lo,lt,hi,pp,qp,full,rfl⟩,other⟩
    refine mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ?_,lt,full⟩,other⟩,rfl⟩
    exact ⟨table.mpr ⟨⟨lo,lt.trans hi⟩,pp⟩,table.mpr ⟨⟨lo.trans lt.le,hi⟩,qp⟩⟩

/-- Pairs witnessing congestion independently of the two factors of the center. -/
private noncomputable def narrowPairs : Finset (ℕ×ℕ) :=
  {(191,197),(179,211),(157,241),(151,251),(163,233),(191,199),(193,197),(181,211)}

private noncomputable def widerPairs : Finset (ℕ×ℕ) :=
  {(131,251),(137,241),(173,191),(157,211),(167,199),(163,211),(173,199)}

private noncomputable def witnesses (P : Finset (ℕ×ℕ)) (N W m : ℕ) :=
  (P.filter (fun z => Nat.dist (z.1*z.2) N<W ∧ (z.1*z.2)%m=N%m)).image fun z => z.1*z.2

private theorem certified (P : Finset (ℕ×ℕ)) (N W m : ℕ)
    (good : ∀ z∈P,Eligible (z.1*z.2) z.1 z.2 ∧ (z.1*z.2).Coprime N) (big : 1<N) :
    witnesses P N W m⊆((survivors N W m).erase N).filter (·.Coprime N) := by
  intro n hm
  obtain ⟨z,zm,rfl⟩ := mem_image.mp hm
  obtain ⟨pm,grid⟩ := mem_filter.mp zm
  obtain ⟨el,co⟩ := good z pm
  have ne : z.1*z.2≠N := by
    intro eq
    rw [eq,Nat.coprime_self] at co
    omega
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_survivors.mpr ⟨⟨z.1,z.2,el⟩,grid⟩⟩,co⟩

theorem centers : Eligible 37909 167 227 ∧ Eligible 37901 151 251 ∧
    Nat.dist 37909 37901=8 ∧ Eligible 33673 151 223 ∧ Eligible 33823 149 227 ∧
    Nat.dist 33673 33823=150 := by decide +kernel

/-- Each choice through eight leaves three other eligible products even after
discarding every product sharing a prime with the center. -/
theorem narrow_collisions {m : ℕ} (one : 1≤m) (top : m≤8) :
    3≤(((survivors 37909 300 m).erase 37909).filter (·.Coprime 37909)).card := by
  have counts : ∀ k∈Icc 1 8, 3≤(witnesses narrowPairs 37909 300 k).card := by decide +kernel
  exact (counts m (mem_Icc.mpr ⟨one,top⟩)).trans (card_le_card
    (certified narrowPairs 37909 300 m (by decide +kernel) (by decide)))

/-- The same strict 300-unit window at a center just eight units away. -/
theorem narrow_isolated : survivors 37901 300 7={37901} := by decide +kernel

/-- Increasing the range of moduli through sixteen still leaves two
other coprime products at this second center. -/
theorem wider_collisions {m : ℕ} (one : 1≤m) (top : m≤16) :
    2≤(((survivors 33673 800 m).erase 33673).filter (·.Coprime 33673)).card := by
  have counts : ∀ k∈Icc 1 16, 2≤(witnesses widerPairs 33673 800 k).card := by decide +kernel
  exact (counts m (mem_Icc.mpr ⟨one,top⟩)).trans (card_le_card
    (certified widerPairs 33673 800 m (by decide +kernel) (by decide)))

theorem wider_isolated : survivors 33823 800 16={33823} := by decide +kernel

end PrimeFactors.PrimeGridWindowExamples
