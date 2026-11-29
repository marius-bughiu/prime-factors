import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

/-! # Residue formulas for leading bits of paired grid coefficients -/

namespace PrimeFactors.HigherGridParityResidues

open Finset

/-- The exact divided grid coefficient is odd on these positions. -/
def gate (a r N i : ℕ) : ℕ :=
  if (N*i)^2 % 16 = a ∧ Odd ((((N*i)^2-a)/16).choose r) then 1 else 0

/-- The open Jacobi-prefix parity uses positive odd positions below U/2. -/
noncomputable def floorSum (a r U p q : ℕ) : ℕ :=
  ∑ t ∈ range (U/4), let i := 2*t+1
                     gate a r (p*q) i * (i*(p*q)/U + i*p/U + i*q/U)

/-- Only three, four, five or six low residue bits occur in these small tables,
depending on the degree. At degree zero the width is eight. -/
def width (r : ℕ) : ℕ :=
  if r=0 then 8 else if r=1 then 16 else if r≤3 then 32 else 64

/-- The three low bits of the divided square suffice for every r<8. -/
def smallGate (a r N i : ℕ) : ℕ :=
  if (N*i)^2 % 16 = a ∧ Odd ((((N*i)^2%128)/16).choose r) then 1 else 0

/-- Paired residue lanes after complete-period summation. -/
noncomputable def code (a r p q : ℕ) : ℕ :=
  let L := width r
  let x := p%L
  let y := q%L
  (∑ b ∈ range (L/2), smallGate a r (x*y) b * (b*(x*y)/L + b*x/L + b*y/L)) % 2

end PrimeFactors.HigherGridParityResidues
