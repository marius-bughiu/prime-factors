import Mathlib.Tactic

/-! # Half-open square waves and their one-wave shift correlations -/

namespace PrimeFactors.SquareWaveShiftCorrelation

/-- Sign on cell i of an alternating wave with a constant stretch of w cells. -/
noncomputable def sign (w i : ℕ) : ℚ := (-1)^(i/w)

/-- Correlation of one sign with its translate on the uniform grid. -/
noncomputable def triangle (w t : ℕ) : ℚ := sign w t*(1-2*(t%w : ℕ)/w)

end PrimeFactors.SquareWaveShiftCorrelation
