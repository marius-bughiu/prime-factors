import PrimeFactors.OddPrefixQuarterCollision

/-! Authentic Jacobi readings for the two specified rows at width 50,021. -/
namespace PrimeFactors.OddGridSplitReadings

open OddPrefixQuarterCollision (measured)
open private floors from PrimeFactors.OddPrefixQuarterCollision

theorem measured_control :
    4501891*4301959=19366950504469 ∧ 1000423*1100513=1100978516999 ∧
    19366950504469%100042=153 ∧ 1100978516999%100042=153 ∧
    4501891%50021=1 ∧ 4301959%50021=153 ∧ 1000423%50021=3 ∧ 1100513%50021=51 ∧
    (∀j : Fin 327,measured 50021 19366950504469 j=measured 50021 1100978516999 j) ∧
    measured 50021 19366950504469 327=0 ∧ measured 50021 1100978516999 327=1 ∧
    327*19366950504469/50021=126606681493 ∧ 327*1100978516999/50021=7197376603 := by
  have left (j : ℕ) : measured 50021 19366950504469 j=floors 4501891 4301959 50021 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=4501891) (q:=4301959)
      (by norm_num) (by norm_num) (by decide) j 50021
  have right (j : ℕ) : measured 50021 1100978516999 j=floors 1000423 1100513 50021 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=1000423) (q:=1100513)
      (by norm_num) (by norm_num) (by decide) j 50021
  simp only [left,right]; decide +kernel

end PrimeFactors.OddGridSplitReadings
