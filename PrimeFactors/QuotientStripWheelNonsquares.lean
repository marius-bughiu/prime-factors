import PrimeFactors.QuotientStripWheelWindow
import PrimeFactors.QuotientStripSquareCount
import PrimeFactors.OffsetWinnerExamples

/-!
# Distinct false positives of the quotient-strip wheel

For an odd semiprime with both prime factors at least 2^1023, removing all
integer squares from the near-minimum witnesses preserves the four wheel
bounds. Every remaining discriminant is a positive integer nonsquare whose
residue passes the exact weighted factor-pair gate. The bounds also apply to
the ascending scan strictly before its smaller factor under the stated ratio.
-/

namespace PrimeFactors.QuotientStripWheelNonsquares

open Finset QuotientStripScheduleCost QuotientStripSlopeRestart QuotientStripSurvivingBlocks
open QuotientStripWheelWindow

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Distinct positive integer nonsquares admitted by the exact modular gate. -/
noncomputable def nonsquares (n origin cutoff M : ℕ) : Finset ℤ := by
  classical
  exact (tests n origin cutoff M).filter fun D => ¬IsSquare D

theorem mem_nonsquares {n origin cutoff M : ℕ} {D : ℤ} :
    D∈nonsquares n origin cutoff M ↔ D∈tests n origin cutoff M ∧ ¬IsSquare D := by
  classical
  exact mem_filter

abbrev Milestones (n origin cutoff : ℕ) := Bounds (fun M => (nonsquares n origin cutoff M).card) 0

theorem window {p q origin cutoff : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (pl : 2^1023≤p) (ql : 2^1023≤q) (W : Window (p*q) origin cutoff) :
    Milestones (p*q) origin cutoff := by
  classical
  have mass := close_milestones hp hq hne odd W
  have remove {M C : ℕ} (count : C+2^333 < (closeTests (p*q) origin cutoff M).card) :
      C < (nonsquares (p*q) origin cutoff M).card := by
    apply (QuotientStripSquareCount.false_bound hp hq hne pl ql _ closeTests_rows count).trans_le
    apply card_le_card
    intro D h
    obtain ⟨mem,nonsq⟩ := mem_filter.mp h
    exact mem_nonsquares.mpr ⟨closeTests_subset _ _ _ _ mem,nonsq⟩
  exact ⟨remove mass.through_five,remove mass.through_seven,remove mass.through_eleven,
    remove mass.through_thirteen⟩

private theorem smaller_large {p q : ℕ} (lo : 2^2047≤p*q) (ratio : 4*q≤5*p) : 2^1023≤p := by
  by_contra! small
  have sq := Nat.pow_le_pow_left small.le 2
  nlinarith only [sq,lo,Nat.mul_le_mul_left p ratio]

theorem full_sweep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (odd : Odd (p*q))
    (pl : 2^1023≤p) (ql : 2^1023≤q) (lo : 2^2047≤p*q) (hi : p*q<2^2048) :
    Milestones (p*q) (first (p*q)) (p*q).sqrt :=
  window hp hq hne odd pl ql (full_window lo hi)

theorem before_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p<q) (odd : Odd (p*q))
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (ratio : 4*q≤5*p) :
    Milestones (p*q) (first (p*q)) p :=
  let pl := smaller_large lo ratio
  window hp hq order.ne odd pl (pl.trans order.le) (first_window lo hi ratio)

theorem clipped_before_factor {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p<q) (odd : Odd (p*q))
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (ratio : 4*q≤5*p)
    (threshold : 400*(p*q)≤289*(2^1024-4)^2) (partner : 2^1024-1≤D) :
    Milestones (p*q) (clippedStart (p*q) D) p :=
  let pl := smaller_large lo ratio
  window hp hq order.ne odd pl (pl.trans order.le) (clipped_window lo hi ratio threshold partner)

open FullWidthQuarticLaterMidpoint in
/-- All four nonsquare counts on the certified constructed quartic control,
strictly before the smaller factor and after the equal-width partner restart. -/
theorem quartic_before_factor : Milestones N (clippedStart N (2^1024-1)) p := by
  obtain ⟨certificate,_,ordered,_,lo,hi⟩ := FullWidthQuarticLaterMidpoint.data
  have prod : p*q=N := by simpa only [List.prod_cons,List.prod_nil,mul_one] using certificate.1
  have odd := (p_prime.odd_of_ne_two (by decide +kernel)).mul (q_prime.odd_of_ne_two (by decide +kernel))
  exact prod ▸ clipped_before_factor p_prime q_prime ordered odd (prod ▸ lo) (prod ▸ hi)
    (by decide +kernel) (by decide +kernel) le_rfl

open OffsetWinnerExamples in
/-- On the independent control the two primality proofs are supplied by the
separately generated Pocklington certificate. This uses the original origin. -/
theorem fresh_before_factor (hp : fresh.p.Prime) (hq : fresh.q.Prime) :
    Milestones fresh.N (first fresh.N) fresh.p := by
  have prod : fresh.p*fresh.q=fresh.N := by decide +kernel
  have odd := (hp.odd_of_ne_two (by decide +kernel)).mul (hq.odd_of_ne_two (by decide +kernel))
  exact prod ▸ before_factor hp hq (by decide +kernel) odd
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeFactors.QuotientStripWheelNonsquares
