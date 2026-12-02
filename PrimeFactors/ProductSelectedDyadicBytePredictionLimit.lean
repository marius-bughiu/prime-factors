import PrimeFactors.ByteSeventeenEarlyParity
import PrimeFactors.LargeDyadicBytePredictionLimit

/-! # Earliest sharp endpoint with public-product-dependent choice

Every product class ending in byte 17 obstructs every single dyadic site
strictly before one sixteenth. At one sixteenth a fixed site attains half
on every eligible product class. This concerns uniform ordered unit pairs. -/

namespace PrimeFactors.ProductSelectedDyadicBytePredictionLimit

open AdaptiveByteFrequency OneBitBytePrediction FixedDyadicBytePredictionLimit
open NinthPrefixRefinement (raw)

private theorem double_raw (w j p q : ℕ) : raw (2*w) p q (2*j)=raw w p q j := by
  unfold NinthPrefixRefinement.raw TripledDyadicPrefix.raw
  simp only [Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by decide : 0<2)]

private theorem double_bit {h : ℕ} (r : U h) (w j : ℕ) :
    bit r (2*w) (2*j)=bit r w j := by
  funext a; simp only [bit,double_raw]

/-- Every public remainder ending in 17 obstructs all earlier sites
at once. The numerator may be even or zero. -/
theorem selected_site_loss {h : ℕ} (depth : 8≤h) (r : U h) (cls : r.val.val%256=17)
    (d j : ℕ) (room : d≤h) (early : 16*j<2^d) (g : Bool → ℕ) :
    score r (bit r (2^d) j) g<2*2^(h-3) := by
  induction d generalizing j with
  | zero => exact ByteSeventeenEarlyParity.small_site_loss depth r cls (by decide) early g
  | succ d ih =>
    by_cases small : d+1≤8
    · exact ByteSeventeenEarlyParity.small_site_loss depth r cls small early g
    by_cases odd : Odd j
    · have large : 9≤d+1 := by omega
      exact LargeDyadicBytePredictionLimit.large_site_loss large room odd r (by omega) g
    · have ej : j=2*(j/2) := by rw [Nat.odd_iff] at odd; omega
      rw [ej,pow_succ',double_bit]
      rw [pow_succ'] at early
      exact ih (j/2) (by omega) (by omega)

/-- On each of the obstructing classes one sixteenth attains exactly half
with one guess per bit, giving the sharp worst-case endpoint. -/
theorem exact_threshold {h : ℕ} (depth : 8≤h) (r : U h) (cls : r.val.val%256=17) :
    (∀ d j : ℕ,d≤h → 16*j<2^d → ∀ g : Bool → ℕ,
      score r (bit r (2^d) j) g<2*2^(h-3)) ∧
    ∃ g : Bool → ℕ,score r (bit r 16 1) g=2*2^(h-3) := by
  refine ⟨selected_site_loss depth r cls,?_⟩
  have eq : bit r 16 1=prefixBit r 2 := (double_bit r 16 1).symm
  rw [eq]
  exact ⟨_,sixteenth_sharp depth r (by omega)⟩

end PrimeFactors.ProductSelectedDyadicBytePredictionLimit
