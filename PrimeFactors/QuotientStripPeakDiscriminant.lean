import PrimeFactors.QuotientStripPeakCover
import PrimeFactors.QuotientStripCoverDiscriminants

/-!
# Distinct discriminants in a complete real-ratio cover

A discriminant key may be shared globally across all weight choices.
Within one bin, strictly positive trace labels have distinct squares,
so the geometric peak-row lower bound applies to this key.
-/

namespace PrimeFactors.QuotientStripPeakDiscriminant
open QuotientStripPeakCover QuotientStripCoverDiscriminants

/-- Across every bin and every weight choice, merge all equal discriminants.
The visit count plus the number of distinct discriminants, including zero,
exceeds the given threshold. Each input bin contributes the full set of
enclosed integer labels on its nonempty rounded factor interval. -/
theorem discriminants_full_width {ι : Type*} (bins : Finset ι)
    (lo hi : ι→ℝ) (a b : ι→ℕ) {N : ℕ} (lower : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^406<bins.card+(keySet bins (Real.sqrt N) lo hi a b
      (fun i z => disc N (a i,b i,z))).card := by
  have np : 0<N := (by positivity : 0<(2:ℕ)^2047).trans_le lower
  exact keySet_full_width bins lo hi a b lower _
    (fun i im => injOn_live np (valid i im).1 (valid i im).2.1 (weights i im)) valid weights covers

end PrimeFactors.QuotientStripPeakDiscriminant
