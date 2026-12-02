import PrimeFactors.PrefixSignPrimeFrequency
import PrimeFactors.RationalPrefixOffsetParity

/-! # Sign prediction with all nearby prefix parities

Observe the product modulo 128, the width-64 Jacobi parity grid, and the parity
at every displacement of magnitude at most 2^1017 around each interior grid
point. On the specified population of 2,048-bit products the extra entries
are determined by the original grid. -/

namespace PrimeFactors.OffsetGridSignFrequency

open Finset JointDyadicPrimeFrequency LastGridPrimeFrequency PrefixSignPrimeFrequency

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] population

abbrev Offset := {s : ℤ // s.natAbs ≤ 2^1017}
abbrev Observation := Word × (Fin 63 → Offset → ZMod 2)

/-- Index 0 is the first interior grid point, at N/64. -/
noncomputable def observe (N : ℕ) : Observation :=
  (measured N, fun i s =>
    (JacobiEighthParity.characterSum N
      (((((i.val + 1) * N / 64 : ℕ) : ℤ) + s.val).toNat) : ZMod 2))

/-- Generate all the offset parities using just the original observation. -/
noncomputable def expand (w : Word) : Observation :=
  (w, fun i s => w.2 (i.val + 1) + (s.val : ZMod 2))

theorem observe_eq {p q : ℕ} (h : (p,q) ∈ population eligible) :
    observe (p*q) = expand (measured (p*q)) := by
  have size := JointDyadicPrimeFrequency.full_size (C:=eligible) (p:=p) (q:=q) h
  have primes := (JointDyadicPrimeFrequency.mem_sample (p:=p) (q:=q)).mp h
  unfold observe expand
  refine Prod.ext rfl ?_
  funext i s
  exact RationalPrefixOffsetParity.full_width primes.1 primes.2.1 size.1
    (size.1.trans size.2.1.le) (Nat.succ_pos i.val) (by omega) s.property

open scoped Classical in
noncomputable def kept (keep : Observation → Prop) : Finset (ℕ × ℕ) :=
  (population eligible).filter fun z => keep (observe (z.1*z.2))

open scoped Classical in
noncomputable def successes (keep : Observation → Prop) (guess : Observation → Bool) :
    Finset (ℕ × ℕ) :=
  (kept keep).filter fun z => guess (observe (z.1*z.2)) = positive z.1 z.2

/-- On every nonempty selection made from the enlarged observation, any
prediction of the ordinary sum sign still succeeds on 49.9039%–50.0961%
of the selected actual products, subject to the same endpoint estimates. -/
theorem frequency {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r)
    (keep : Observation → Prop) (guess : Observation → Bool) (nonempty : (kept keep).Nonempty) :
    0 < (kept keep).card ∧ 0.499039 < ((successes keep guess).card : ℝ) / (kept keep).card ∧
      ((successes keep guess).card : ℝ) / (kept keep).card < 0.500961 := by
  classical
  let k := keep ∘ expand
  let g := guess ∘ expand
  have kept_eq : kept keep = population (selected k) := by
    ext ⟨p,q⟩
    rw [kept, mem_filter, (measured_event k g).1]
    exact and_congr_right fun h => by rw [observe_eq h]; rfl
  have good_eq : successes keep guess = population (correct k g) := by
    ext ⟨p,q⟩
    rw [successes, mem_filter, kept_eq, (measured_event k g).2]
    exact and_congr_right fun h => by
      rw [observe_eq ((measured_event k g).1.mp h).1]
      rfl
  obtain ⟨⟨p,q⟩,hpq⟩ := nonempty
  rw [kept_eq] at hpq
  rw [population, Finset.mem_biUnion] at hpq
  obtain ⟨c,hc,_⟩ := hpq
  rw [kept_eq, good_eq]
  exact PrefixSignPrimeFrequency.frequency left right k g ⟨c,hc⟩

end PrimeFactors.OffsetGridSignFrequency
