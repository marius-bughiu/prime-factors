import PrimeFactors.FundamentalPellReading
import Mathlib.Data.Nat.Factorization.Basic

/-! # Removing square powers from a supplied norm-one unit

The least positive solution in ℤ[√D] determines solvability of negative Pell
for D congruent to one or two modulo four. Its exponent need not be recovered:
integer square roots remove its even-exponent ambiguity from any supplied
nontrivial positive solution. -/

namespace PrimeFactors.PellUnitOddPart

/-- Two successive exponent increments preserve the trace coordinate modulo
twice the radicand, without a parity hypothesis on the radicand. -/
theorem trace_period_two (D : ℕ) (a : Pell.Solution₁ (D : ℤ)) (k : ℕ) :
    ((a ^ (k + 2)).x : ZMod (2 * D)) = ((a ^ k).x : ZMod (2 * D)) := by
  have integer : (a ^ (k+2)).x = (a^k).x + (2 * D : ℕ) *
      ((a ^ k).x * a.y ^ 2 + (a ^ k).y * a.x * a.y) := by
    rw [pow_succ, pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.x_mul,
      Pell.Solution₁.y_mul]
    push_cast
    linear_combination (a ^ k).x * a.prop_x
  rw [integer]
  push_cast
  have vanishes : (2 : ZMod (2 * D)) * D = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2 * D)
  rw [vanishes, zero_mul, add_zero]

theorem odd_trace (D : ℕ) (a : Pell.Solution₁ (D : ℤ)) (j : ℕ) :
    ((a ^ (2*j+1)).x : ZMod (2*D)) = (a.x : ZMod (2*D)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, trace_period_two, ih]

/-- The positive sign cannot be the first-coordinate residue of the fundamental
solution. The coprime descent already rules out the smaller half being a
multiple of the whole radicand. -/
theorem fundamental_ne_one {D : ℕ} (branch : D % 4 = 1 ∨ D % 4 = 2) (size : 1 < D)
    {a : Pell.Solution₁ (D : ℤ)} (fund : Pell.IsFundamental a) :
    (a.x : ZMod (2*D)) ≠ 1 := by
  intro trivial
  have xpos := Int.toNat_of_nonneg fund.x_pos.le
  have cast : (a.x.toNat : ZMod (2*D)) = (a.x : ZMod (2*D)) := by
    exact_mod_cast congrArg (fun x : ℤ => (x : ZMod (2*D))) xpos
  have rem := (ZMod.natCast_eq_natCast_iff' a.x.toNat 1 (2*D)).mp
    (by simpa only [Nat.cast_one] using cast.trans trivial)
  rw [Nat.mod_eq_of_lt (show 1 < 2*D by omega)] at rem
  have expansion := Nat.mod_add_div a.x.toNat (2*D)
  rw [rem, Nat.mul_assoc] at expansion
  have div : D ∣ a.x.toNat/2 := ⟨a.x.toNat / (2*D), by omega⟩
  have gcd := Nat.gcd_eq_right div
  rcases FundamentalPellReading.descent branch size fund with h | ⟨h, _⟩
  · omega
  · have one := h.gcd_eq_one
    omega

/-- From a supplied first coordinate, return the remaining coordinate and the
number of integer square roots taken. -/
def strip (D x : ℕ) : ℕ × ℕ :=
  if h : 1 < x ∧ x % (2*D) = 1 then
    let result := strip D ((x+1)/2).sqrt
    (result.1, result.2 + 1)
  else (x, 0)
termination_by x
decreasing_by
  exact lt_of_le_of_lt (Nat.sqrt_le_sqrt (show (x+1)/2 ≤ x by omega))
    (Nat.sqrt_lt_self h.1)

private theorem nat_residue {D : ℕ} (size : 1 < D)
    {a : Pell.Solution₁ (D : ℤ)} (pos : 0 ≤ a.x) :
    a.x.toNat % (2*D) = 1 ↔ (a.x : ZMod (2*D)) = 1 := by
  have cast := congrArg (fun x : ℤ => (x : ZMod (2*D))) (Int.toNat_of_nonneg pos)
  simp only [Int.cast_natCast] at cast
  rw [←cast, ←Nat.cast_one (R := ZMod (2*D)), ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (show 1 < 2*D by omega)]

private theorem square_trace {D : ℕ} (a : Pell.Solution₁ (D : ℤ)) (pos : 0 < a.x) :
    (a^2).x.toNat + 1 = 2*a.x.toNat^2 := by
  have eq : (a^2).x + 1 = 2*a.x^2 := by
    rw [sq, Pell.Solution₁.x_mul]
    linear_combination -a.prop_x
  have pp := Pell.Solution₁.x_pow_pos pos 2
  exact_mod_cast (show ((a^2).x.toNat : ℤ)+1=2*(a.x.toNat : ℤ)^2 by
    rw [Int.toNat_of_nonneg pp.le,Int.toNat_of_nonneg pos.le]; exact eq)

private theorem square_residue {D : ℕ} (a : Pell.Solution₁ (D : ℤ)) :
    ((a^2).x : ZMod (2*D)) = 1 := by simpa using trace_period_two D a 0

/-- Raising a positive unit with nontrivial trace residue to a power of two
requires exactly the corresponding number of inverse squarings. -/
theorem strip_two_power {D : ℕ} (size : 1 < D) (a : Pell.Solution₁ (D : ℤ))
    (large : 1 < a.x) (nontrivial : (a.x : ZMod (2*D)) ≠ 1) (t : ℕ) :
    strip D (a^(2^t)).x.toNat = (a.x.toNat,t) ∧
      2^(2^t) ≤ (a^(2^t)).x.toNat := by
  induction t with
  | zero =>
    have pos := Int.toNat_of_nonneg (show 0 ≤ a.x by omega)
    have stop := (nat_residue size (show 0 ≤ a.x by omega)).not.mpr nontrivial
    simp [strip, stop]
    omega
  | succ t ih =>
    let b := a^(2^t)
    have pos := Pell.Solution₁.x_pow_pos (show 0 < a.x by omega) (2^t)
    obtain ⟨previous, lower⟩ := ih
    change strip D b.x.toNat = _ at previous
    change 2^(2^t) ≤ b.x.toNat at lower
    have lb : 1 < 2^(2^t) := Nat.one_lt_pow (by positivity) (by decide)
    have trace := square_trace b pos
    have pos' := Pell.Solution₁.x_pow_pos pos 2
    have residue := (nat_residue size pos'.le).mpr (square_residue b)
    have large' : 1 < (b^2).x.toNat := by nlinarith [trace, lower, lb]
    have next : (((b^2).x.toNat+1)/2).sqrt=b.x.toNat := by
      rw [trace,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.sqrt_eq']
    rw [pow_succ, pow_mul]
    change strip D (b^2).x.toNat = _ ∧ _ ≤ (b^2).x.toNat
    constructor
    · rw [strip, dif_pos ⟨large',residue⟩,next,previous]
    · rw [pow_mul]
      have sqBound := Nat.pow_le_pow_left lower 2
      nlinarith [sqBound,trace,lb,lower]

/-- The coordinate comes from the odd power in the fundamental-unit expansion.
The explicit work bound applies even if the supplied exponent is unknown. -/
theorem supplied {D : ℕ} (branch : D % 4 = 1 ∨ D % 4 = 2) (size : 1 < D)
    (a : Pell.Solution₁ (D : ℤ)) (large : 1 < a.x) (nonneg : 0 ≤ a.y) :
    let result := strip D a.x.toNat
    ((∃ u v : ℕ, u^2 + 1 = D*v^2) ↔ (result.1 : ZMod (2*D)) = -1) ∧
      2^(2^result.2) ≤ a.x.toNat := by
  obtain ⟨f, fund⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (a.d_pos_of_one_lt_x large) (a.d_nonsquare_of_one_lt_x large)
  obtain ⟨k,hk⟩ := fund.eq_pow_of_nonneg (a := a) (by omega) nonneg
  have nz : k ≠ 0 := by
    rintro rfl
    simp [hk] at large
  obtain ⟨t,m,⟨j,hj⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have mpos : m ≠ 0 := by omega
  let b := f^m
  have xp := Pell.Solution₁.x_pow_pos fund.x_pos m
  have yp : 0 < b.y := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mpos
    exact Pell.Solution₁.y_pow_succ_pos fund.x_pos fund.2.1 j
  have big : 1 < b.x := by
    change 0 < b.x at xp
    have dpos := fund.d_pos
    nlinarith only [xp,yp,b.prop_x,dpos,mul_pos dpos (sq_pos_of_pos yp)]
  have parity : (b.x : ZMod (2*D)) = (f.x : ZMod (2*D)) := by
    dsimp [b]; rw [show m=2*j+1 by omega,odd_trace]
  have nontrivial := fun h => fundamental_ne_one branch size fund (parity.symm.trans h)
  have ha : a=b^(2^t) := by rw [hk,hm,Nat.mul_comm (2^t) m,pow_mul]
  have ⟨answer,cost⟩ := strip_two_power size b big nontrivial t
  rw [←ha] at answer cost
  simp only [answer]
  have cast := congrArg (fun x : ℤ => (x : ZMod (2*D))) (Int.toNat_of_nonneg xp.le)
  simp only [Int.cast_natCast] at cast
  exact ⟨by rw [cast,parity]; exact FundamentalPellReading.negative_iff branch size fund,cost⟩

/-- Natural-coordinate entry point. The procedure uses only the first
coordinate; the norm equation is its input guarantee. -/
theorem supplied_trace {D x y : ℕ} (branch : D % 4 = 1 ∨ D % 4 = 2)
    (size : 1 < D) (large : 1 < x) (norm : x^2 = 1 + D*y^2) :
    ((∃ u v : ℕ, u^2 + 1 = D*v^2) ↔ ((strip D x).1 : ZMod (2*D)) = -1) ∧
      (strip D x).2 ≤ x.log2.log2 := by
  let a := Pell.Solution₁.mk (d := (D : ℤ)) (x : ℤ) (y : ℤ) (by
    have eq : (x : ℤ)^2 = 1 + (D : ℤ)*(y : ℤ)^2 := by exact_mod_cast norm
    linarith)
  have h := supplied branch size a (by change (1 : ℤ) < x; exact_mod_cast large)
    (by change 0 ≤ (y : ℤ); positivity)
  change (_ ↔ _) ∧ _ ≤ _ at h
  simp only [a, Pell.Solution₁.x_mk, Int.toNat_natCast] at h
  have bound := (Nat.le_log2 (show x ≠ 0 by omega)).mpr h.2
  have positive : 0 < x.log2 := lt_of_lt_of_le (Nat.two_pow_pos _) bound
  exact ⟨h.1,(Nat.le_log2 positive.ne').mpr bound⟩

/-- Both initial traces have residue one. Each terminating trace is the trace
of a genuine third power, visibly larger than a verified smaller unit. -/
theorem controls :
    strip 5 557288527109761 = (2889, 2) ∧ 2889 % 10 = 9 ∧
    557288527109761^2 = 1 + 5*249227005939632^2 ∧ 9^2 = 1 + 5*4^2 ∧
    strip 21 885341324449 = (665335, 1) ∧ 665335 % 42 = 13 ∧
    885341324449^2 = 1 + 21*193197315960^2 ∧ 55^2 = 1 + 21*12^2 := by
  have step {D x : ℕ} (h : 1 < x ∧ x % (2*D) = 1) (k : ℕ)
      (root : (x+1)/2 = k^2) :
      strip D x = ((strip D k).1,(strip D k).2+1) := by
    rw [strip, dif_pos h, root, Nat.sqrt_eq']
  have stop {D x : ℕ} (h : x % (2*D) ≠ 1) : strip D x = (x,0) := by
    rw [strip, dif_neg (by simp [h])]
  rw [step (D := 5) (x := 557288527109761) (by decide) 16692641 (by decide),
    step (D := 5) (x := 16692641) (by decide) 2889 (by decide),
    stop (D := 5) (x := 2889) (by decide),
    step (D := 21) (x := 885341324449) (by decide) 665335 (by decide),
    stop (D := 21) (x := 665335) (by decide)]
  decide +kernel

end PrimeFactors.PellUnitOddPart
