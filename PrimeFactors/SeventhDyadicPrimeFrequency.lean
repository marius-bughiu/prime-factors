import PrimeFactors.SeventhDyadicReading
import PrimeFactors.JointDyadicPrimeFrequency

/-! # Frequency of a unique low-byte sum after a seventh prefix reading

The smaller and larger primes range over the separated intervals from
`LastGridPrimeFrequency`. The analytic inputs are the two published BMOR
endpoint estimates. `SeventhDyadicReading` identifies the genuine observations
whose two possible sums survive the extra parity through 3N/128. -/

namespace PrimeFactors.SeventhDyadicPrimeFrequency

open Finset JointDyadicPrimeFrequency SeventhDyadicReading

attribute [local irreducible] population

/-- Keep the cells in a given selection where seven readings determine the sum. -/
noncomputable def resolved (C : Finset Cell) : Finset Cell := C.filter fun c =>
  ¬losing (residue c.1) (residue c.2)=true

noncomputable abbrev successes := resolved eligible

/-- Exactly 24 of the 1024 eligible ordered cells remain ambiguous. -/
theorem counts : successes.card=1000 ∧ (eligible\successes).card=24 := by
  have good : successes.card=1000 := by decide +kernel
  have total : eligible.card=1024 := by decide +kernel
  have sub : successes⊆eligible := filter_subset ..
  exact ⟨good,by rw [card_sdiff sub,total,good]⟩

/-- The numerator counts actual products for which either the six readings
already gave a unique answer or the seventh removes their ambiguity. -/
theorem mem_success {p q : ℕ} : (p,q)∈population successes ↔
    (p,q)∈population eligible ∧
      ¬(JointDyadicSumClasses.ambiguous ((p*q)%256) (JointDyadicSumClasses.measured (p*q)) ∧
        keeps (JointDyadicSumClasses.measured (p*q)) (measurement (p*q)%2)) := by
  let P (a b : ℕ) := ¬losing a b=true
  change (p,q)∈population (eligible.filter fun c=>P (residue c.1) (residue c.2)) ↔ _
  rw [mem_filter_residues (C:=eligible) (p:=p) (q:=q) P]
  apply and_congr_right
  intro inside
  obtain ⟨pp,qp,_,_,_,_,one⟩ := JointDyadicPrimeFrequency.mem_sample.mp inside
  have ordered := (JointDyadicPrimeFrequency.full_size inside).2.1
  rw [←(refine_measured pp qp ordered.ne one).1]
  dsimp only [P,losing]
  rw [← Nat.mul_mod p q 128,Nat.mod_mod_of_dvd _ (by decide : 64∣128)]

/-- Fraction of distinct prime products in the separated intervals, conditional
on the low product remainder being one modulo eight. -/
theorem frequency {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) :
    let H:=(population successes).card
    let T:=(population eligible).card
    0<T ∧ 0.97647 < (H:ℝ)/T ∧ (H:ℝ)/T < 0.97666 := by
  have sub : successes⊆eligible := filter_subset ..
  obtain ⟨Z,z,split,good,bad⟩ := partition_estimates left right sub
  have eq := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at eq
  rw [counts.1] at good
  rw [counts.2] at bad
  push_cast at good bad
  have pos : (0:ℝ)<(population eligible).card := by nlinarith only [good.1,bad.1,eq,z]
  refine ⟨by exact_mod_cast pos,(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;>
    nlinarith only [good.1,good.2,bad.1,bad.2,eq,z]

/-- Cells on which the original six readings gave two possible sums. -/
noncomputable def earlierFailures : Finset Cell := eligible.filter fun c =>
  (residue c.1*residue c.2)%128=49 ∧ (residue c.1%8=3 ∨ residue c.1%8=5)

theorem mem_earlier_failures {p q : ℕ} : (p,q)∈population earlierFailures ↔
    (p,q)∈population eligible ∧
      JointDyadicSumClasses.ambiguous ((p*q)%256) (JointDyadicSumClasses.measured (p*q)) := by
  let P (a b : ℕ) := (a*b)%128=49 ∧ (a%8=3 ∨ a%8=5)
  change (p,q)∈population (eligible.filter fun c=>P (residue c.1) (residue c.2)) ↔ _
  rw [mem_filter_residues (C:=eligible) (p:=p) (q:=q) P]
  apply and_congr_right
  intro inside
  obtain ⟨pp,qp,_,_,_,_,one⟩ := JointDyadicPrimeFrequency.mem_sample.mp inside
  rw [ambiguous_iff pp qp (JointDyadicPrimeFrequency.full_size inside).2.1.ne one]
  dsimp only [P]
  rw [← Nat.mul_mod p q 128,Nat.mod_mod_of_dvd _ (by decide : 8∣128)]

/-- Intersect the earlier failures with the actual seven-reading successes. -/
theorem mem_newly_resolved {p q : ℕ} : (p,q)∈population (resolved earlierFailures) ↔
    (p,q)∈population earlierFailures ∧ (p,q)∈population successes := by
  have read (C : Finset Cell) := mem_filter_residues (C:=C) (p:=p) (q:=q) (fun a b => ¬losing a b=true)
  change (p,q)∈population (resolved earlierFailures) ↔ _ ∧ (p,q)∈population (resolved eligible)
  simp only [resolved,read]
  exact ⟨fun ⟨old,bit⟩=>⟨old,(mem_earlier_failures.mp old).1,bit⟩,fun ⟨old,_,bit⟩=>⟨old,bit⟩⟩

/-- Of the previously ambiguous prime products, the single extra parity
resolves between 24.928% and 25.073%. -/
theorem newly_resolved_frequency {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) :
    let H:=(population (resolved earlierFailures)).card
    let T:=(population earlierFailures).card
    0<T ∧ 0.24928 < (H:ℝ)/T ∧ (H:ℝ)/T < 0.25073 := by
  have sub : resolved earlierFailures ⊆ earlierFailures := filter_subset ..
  have eight : (resolved earlierFailures).card=8 := by decide +kernel
  have all : earlierFailures.card=32 := by decide +kernel
  have rest : (earlierFailures\resolved earlierFailures).card=24 := by rw [card_sdiff sub,all,eight]
  obtain ⟨Z,z,split,good,bad⟩ := partition_estimates left right sub
  have eq := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at eq
  rw [eight] at good
  rw [rest] at bad
  push_cast at good bad
  have pos : (0:ℝ)<(population earlierFailures).card := by nlinarith only [good.1,bad.1,eq,z]
  refine ⟨by exact_mod_cast pos,(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;>
    nlinarith only [good.1,good.2,bad.1,bad.2,eq,z]

end PrimeFactors.SeventhDyadicPrimeFrequency
