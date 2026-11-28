import PrimeFactors.FixedRatioPublicEdge

/-!
# Single-label equivalence on the fixed 3:2 edge

The public product cutoff places every eligible pair on the same side of the
stationary ratio. If the fixed row contains a square, its nonnegative root is
therefore the signed gap 3p−2q. The label membership check is part of the
equivalence.
-/

namespace PrimeFactors.FixedRatioPublicEdge

open Finset QuotientStripFixedRationalPrimeBand MixedPrefixSample
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] eligible primes ordered sample

/-- The event refers to the full original interval of integer labels. -/
def RowHit (N : ℕ) : Prop := ∃ z∈labels N 15, IsSquare (z^2-24*(N:ℤ))

/-- The square test on the single label, with its row membership, is equivalent
to occurrence of a square anywhere in the fixed row. -/
theorem row_hit_iff {p q : ℕ} (el : (p,q)∈eligible) (edge : Edge (p*q)) :
    RowHit (p*q) ↔
      (forcedLabel (p*q):ℤ)∈labels (p*q) 15 ∧
        IsSquare ((forcedLabel (p*q):ℤ)^2-24*(p*q:ℕ)) := by
  constructor
  · rintro ⟨z,mem,sq⟩
    obtain rfl := every_square el edge mem sq
    exact ⟨mem,sq⟩
  · exact fun h => ⟨_,h⟩

/-- The visible cutoff and q<U already orient the gap, before any row test. -/
theorem oriented {p q : ℕ} (pp : 0<p) (qp : 0<q) (qu : q<U) (edge : Edge (p*q)) :
    2*q<3*p := by
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have hq : (q:ℝ)<U := by exact_mod_cast qu
  have pos : 0<((p*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos pp qp
  have below : lower+delta<(3/2:ℝ) := by norm_num [lower,delta,radius]
  have square := pow_lt_pow_left₀ hq qr.le (by decide : 2≠0)
  have size := square.trans_le edge
  have cap := size.trans (mul_lt_mul_of_pos_right below pos)
  rw [Nat.cast_mul] at cap
  exact_mod_cast (show 2*(q:ℝ)<3*p from (mul_lt_mul_iff_of_pos_right qr).mp (by
    nlinarith only [cap]))

/-- On success the nonnegative integer root gives the smaller and larger
prime in that order. All arithmetic inside the displayed pair is natural. -/
theorem decode_of_row_hit {p q : ℕ} (el : (p,q)∈eligible) (edge : Edge (p*q))
    (hit : RowHit (p*q)) :
    let z := forcedLabel (p*q)
    let d := (z^2-24*(p*q)).sqrt
    ((z+d)/6,(z-d)/4)=(p,q) := by
  have sqpairs : (p,q)∈FixedRatioSquareOccurrences.squarePairs := mem_filter.mpr ⟨el,hit⟩
  rw [FixedRatioSquareOccurrences.squarePairs_eq] at sqpairs
  have m := (mem_filter.mp sqpairs).2
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  have qu : q<U := by simpa only [X,U] using qm.1.2
  have factor := forced pm.2.pos qm.2.pos qu edge m
  have sign := oriented pm.2.pos qm.2.pos qu edge
  have square : (3*p+2*q)^2=24*(p*q)+(3*p-2*q)^2 := by
    zify [sign.le]
    ring
  dsimp only
  rw [←factor,square,Nat.add_sub_cancel_left,Nat.sqrt_eq']
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Clearing both denominators gives exact integer comparisons for the lower
product cutoff and the strict upper cutoff required by a row occurrence. -/
theorem integer_window (N : ℕ) :
    (Edge N ∧ lower*(N:ℝ)<(U:ℝ)^2) ↔
    let a : ℕ := 3*2^523-15*2^19
    2^2572≤(a+1)*N ∧ a*N<2^2572 := by
  let a : ℕ := 3*2^523-15*2^19
  have al : (a:ℝ)=(2:ℝ)^524*lower := by norm_num [a,lower,radius]
  have ar : ((a+1:ℕ):ℝ)=(2:ℝ)^524*(lower+delta) := by norm_num [a,lower,radius,delta]
  have hi : ((2^2572:ℕ):ℝ)=(2:ℝ)^524*(U:ℝ)^2 := by norm_num [U]
  change (_ ∧ _) ↔ (2^2572≤(a+1)*N ∧ a*N<2^2572)
  have loeq : Edge N ↔ (2:ℝ)^524*(U:ℝ)^2≤(2:ℝ)^524*((lower+delta)*N) :=
    (mul_le_mul_iff_of_pos_left (by positivity)).symm
  have hieq : lower*(N:ℝ)<(U:ℝ)^2 ↔ (2:ℝ)^524*(lower*(N:ℝ))<(2:ℝ)^524*(U:ℝ)^2 :=
    (mul_lt_mul_iff_of_pos_left (by positivity)).symm
  rw [loeq,hieq,←hi,←mul_assoc,←ar,←mul_assoc,←al]
  exact_mod_cast Iff.rfl

end PrimeFactors.FixedRatioPublicEdge
