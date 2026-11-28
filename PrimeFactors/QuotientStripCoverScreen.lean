import PrimeFactors.QuotientStripDistinctTraces
import PrimeFactors.QuotientStripMeshResidues

/-!
# Cost after retaining one residue class per trace bin

Any fixed residue modulo a positive integer occurs at least once in each
complete period of consecutive integer labels. A bin may choose its own
residue. Combining this count with the ratio covering bound accounts for
all visits and only the retained labels. A second bound charges each retained
weighted triple once across the entire cover.
-/

namespace PrimeFactors.QuotientStripCoverScreen
open Finset QuotientStripTraceWidth QuotientStripAdaptiveTrace QuotientStripTraceWitnesses
open scoped Classical

/-- A residue class cannot skip a complete period of consecutive integers. -/
theorem interval_bound (m : ℕ) (mp : 0<m) (r lo hi : ℤ) :
    (Icc lo hi).card<m*(1+(QuotientStripResidueRectangle.lane m r lo hi).card) := by
  let n := (QuotientStripResidueRectangle.lane m r lo hi).card
  by_contra! fail
  rw [Int.card_Icc] at fail
  change m*(1+n)≤(hi+1-lo).toNat at fail
  have pos := Nat.mul_pos mp (show 0<1+n by omega)
  have nonneg : 0≤hi+1-lo := by omega
  have mul : (m:ℤ)*((1+n:ℕ):ℤ)≤((hi+1-lo).toNat:ℤ) := by exact_mod_cast fail
  rw [Int.toNat_of_nonneg nonneg] at mul
  have count := QuotientStripMeshResidues.lane_population (r:=r) (lo:=lo) (hi:=hi)
    (by exact_mod_cast mp : 0<(m:ℤ)) (1+n) (by linarith only [mul])
  change 1+n≤n at count
  omega

/-- The chosen residue acts on the integer trace label itself. -/
noncomputable def survivors (m : ℕ) (r : ℤ) (K lo hi : ℝ) (a b : ℕ) : Finset ℤ :=
  (liveLabels K lo hi a b).filter fun z => z ≡ r [ZMOD (m:ℤ)]

theorem live_bound (m : ℕ) (mp : 0<m) (r : ℤ) (K lo hi : ℝ) (a b : ℕ) :
    (liveLabels K lo hi a b).card<m*(1+(survivors m r K lo hi a b).card) := by
  by_cases domain : firstX K hi≤lastX K lo
  · simpa only [survivors,liveLabels,if_pos domain,enclosure,QuotientStripResidueRectangle.lane] using
      interval_bound m mp r (lowerTrace K lo hi a b) (upperTrace K lo hi a b)
  · simpa [survivors,liveLabels,domain] using mp

/-- Distinct surviving triples retain both weights and the integer sum as their key. -/
noncomputable def row (m : ℕ) (r : ℤ) (K lo hi : ℝ) (a b : ℕ) :
    Finset QuotientStripDistinctTraces.Triple :=
  (survivors m r K lo hi a b).image fun z => (a,b,z)

noncomputable def distinct {ι : Type*} (bins : Finset ι) (m : ℕ) (r : ι→ℤ) (K : ℝ)
    (lo hi : ι→ℝ) (a b : ι→ℕ) : Finset QuotientStripDistinctTraces.Triple :=
  bins.biUnion fun i => row m (r i) K (lo i) (hi i) (a i) (b i)

private theorem row_card (m : ℕ) (r : ℤ) (K lo hi : ℝ) (a b : ℕ) :
    (row m r K lo hi a b).card=(survivors m r K lo hi a b).card := by
  apply card_image_of_injective
  intro z w same
  exact congrArg (fun t : QuotientStripDistinctTraces.Triple => t.2.2) same

private theorem row_subset (m : ℕ) (r : ℤ) (K lo hi : ℝ) (a b : ℕ) :
    row m r K lo hi a b⊆QuotientStripDistinctTraces.row K lo hi a b := by
  intro t tm
  obtain ⟨z,zm,rfl⟩ := mem_image.mp tm
  exact mem_image.mpr ⟨z,(mem_filter.mp zm).1,rfl⟩

private theorem thin_sum {ι : Type*} (bins S : Finset ι) (sub : S⊆bins) (m : ℕ) (r : ι→ℤ)
    {K : ℝ} (kp : 0<K) (lo hi : ι→ℝ) (a b : ι→ℕ) (valid : ∀ i∈S, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈S, 0<a i+b i) (depth : ∀ ρ : ℝ, (S.filter fun i => lo i≤ρ ∧ ρ≤hi i).card≤2) :
    (∑ i∈S,(survivors m (r i) K (lo i) (hi i) (a i) (b i)).card)≤4*(distinct bins m r K lo hi a b).card := by
  let R i := row m (r i) K (lo i) (hi i) (a i) (b i)
  have mult (t : QuotientStripDistinctTraces.Triple) : (S.filter fun i => t∈R i).card≤4 := by
    apply le_trans _ (QuotientStripDistinctTraces.multiplicity S kp lo hi a b valid weights depth t)
    apply card_le_card
    intro i im
    obtain ⟨sm,tm⟩ := mem_filter.mp im
    exact mem_filter.mpr ⟨sm,row_subset m (r i) K (lo i) (hi i) (a i) (b i) tm⟩
  have price := QuotientStripDistinctTraces.incidence S (distinct bins m r K lo hi a b) R
    (fun i im _ tm => mem_biUnion.mpr ⟨i,sub im,tm⟩) (fun t _ => by
      convert mult t using 1
      congr 1
      ext i
      simp only [mem_filter])
  exact ((sum_congr rfl fun i _ => (row_card m (r i) K (lo i) (hi i) (a i) (b i)).symm).le).trans price

/-- The cost of visiting the bins and processing every surviving occurrence,
scaled by the modulus, still exceeds 2^675 on a full-size input. -/
theorem occurrences {ι : Type*} (bins : Finset ι) (m : ℕ) (mp : 0<m) (r : ι→ℤ)
    (lo hi : ι→ℝ) (a b : ι→ℕ) {N : ℕ} (width : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^675<m*(bins.card+∑ i∈bins,(survivors m (r i) (Real.sqrt N) (lo i) (hi i) (a i) (b i)).card) := by
  let K := Real.sqrt (N:ℝ)
  have np : 0<N := (by positivity : 0<(2:ℕ)^2047).trans_le width
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast np)
  let cost (i : ι) := m*(1+(survivors m (r i) K (lo i) (hi i) (a i) (b i)).card)
  have each (i : ι) (im : i∈bins) (room : 72≤K*(hi i-lo i)) :
      QuotientStripCoverBudget.labels K (lo i) (hi i) (a i) (b i)<cost i := by
    obtain ⟨l,h,li,ui,_,lh,_,_,_⟩ := QuotientStripPellWidth.rounded_center kp
      (valid i im).1 (valid i im).2.1 (valid i im).2.2 room
    have domain : firstX K (hi i)≤lastX K (lo i) := by exact_mod_cast li.trans (lh.trans ui)
    have bound := live_bound m mp (r i) K (lo i) (hi i) (a i) (b i)
    simpa only [liveLabels,if_pos domain,enclosure,QuotientStripCoverBudget.labels,cost] using bound
  have base := QuotientStripCoverLower.full_width bins lo hi a b cost width valid weights
    (fun i _ => Nat.mul_pos mp (by omega)) each covers
  simpa only [cost,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] using base

/-- Reusing each surviving triple once across the full cover costs at least
this much in distinct triples together with the original bin visits. -/
theorem distinct_cost {ι : Type*} (bins : Finset ι) (m : ℕ) (mp : 0<m) (r : ι→ℤ)
    (lo hi : ι→ℝ) (a b : ι→ℕ) {N : ℕ} (width : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^673<m*(bins.card+(distinct bins m r (Real.sqrt N) lo hi a b).card) := by
  let K := Real.sqrt (N:ℝ)
  have np : 0<N := (by positivity : 0<(2:ℕ)^2047).trans_le width
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast np)
  obtain ⟨S,sub,keep,depth⟩ := QuotientStripThinCover.thin bins lo hi covers
  have low := occurrences S m mp r lo hi a b width (fun i im => valid i (sub im))
    (fun i im => weights i (sub im)) keep
  have upper := thin_sum bins S sub m r kp lo hi a b (fun i im => valid i (sub im))
    (fun i im => weights i (sub im)) depth
  have combined := low.trans_le (Nat.mul_le_mul_left m (Nat.add_le_add (card_le_card sub) upper))
  let C := (distinct bins m r K lo hi a b).card
  change 2^675<m*(bins.card+4*C) at combined
  change 2^673<m*(bins.card+C)
  have comparison : m*(bins.card+4*C)≤4*(m*(bins.card+C)) := by
    calc _ ≤ m*(4*(bins.card+C)) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a:=4)
  rw [show (4:ℕ)*2^673=2^675 by decide +kernel]
  exact combined.trans_le comparison

/-- For two odd factors, the parity a+b is the one containing their actual trace. -/
theorem odd_factor_parity (a b : ℕ) {p q : ℕ} (pp : Odd p) (qp : Odd q) :
    ((a*p+b*q:ℕ):ℤ) ≡ (a:ℤ)+b [ZMOD 2] := by
  have p1 : p ≡ 1 [MOD 2] := Nat.odd_iff.mp pp
  have q1 : q ≡ 1 [MOD 2] := Nat.odd_iff.mp qp
  have eq := (p1.mul_left a).add (q1.mul_left b)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_one] using Int.natCast_modEq_iff.mpr eq

/-- In particular, keeping either parity in each bin leaves more than 2^672
visits plus distinct surviving triples at full input size. -/
theorem parity {ι : Type*} (bins : Finset ι) (r : ι→ℤ)
    (lo hi : ι→ℝ) (a b : ι→ℕ) {N : ℕ} (width : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^672<bins.card+(distinct bins 2 r (Real.sqrt N) lo hi a b).card := by
  have lower := distinct_cost bins 2 (by decide) r lo hi a b width valid weights covers
  rw [show (2:ℕ)^673=2*2^672 by decide +kernel] at lower
  exact Nat.lt_of_mul_lt_mul_left lower

end PrimeFactors.QuotientStripCoverScreen
