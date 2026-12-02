import PrimeFactors.OddPrefixIsolatedWrap
import PrimeFactors.OddPrefixQuarterCollision

/-! # Two genuine products at the isolated higher crossing

The inclusive signed prefix on each product is evaluated via its proved
four-floor expression. The prime factors enter only to certify the readings. -/

namespace PrimeFactors.OddPrefixIsolatedWrapControls
open OddPrefixQuarterCollision (measured)
open private PrimeFactors.OddPrefixQuarterCollision.floors from PrimeFactors.OddPrefixQuarterCollision
set_option maxRecDepth 8192

private abbrev d : ℕ := 1068101
private abbrev left : ℕ := 1026789096333139
private abbrev right : ℕ := 78911325329090393

theorem measured_pair :
    32043031*32044069=left ∧ 280911593*280911601=right ∧
    left%(2*d)=1039 ∧ right%(2*d)=1039 ∧
    measured d left 2056=0 ∧ measured d right 2056=1 ∧
    measured d left 2057=0 ∧ measured d right 2057=0 ∧
    2056*left/d=1976478237601 ∧ 2056*right/d=151897325137425 := by
  have l (j : ℕ) : measured d left j=PrimeFactors.OddPrefixQuarterCollision.floors 32043031 32044069 d j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=32043031) (q:=32044069) (by norm_num) (by norm_num) (by decide) j d
  have r (j : ℕ) : measured d right j=PrimeFactors.OddPrefixQuarterCollision.floors 280911593 280911601 d j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=280911593) (q:=280911601) (by norm_num) (by norm_num) (by decide) j d
  rw [l,r,l,r]
  decide +kernel

end PrimeFactors.OddPrefixIsolatedWrapControls
