import PrimeFactors.AffineCubicRootNorms

/-! # Fixed fractional-linear formulas on cubic roots

Two integer coefficient pairs specify the numerator and denominator. For
a supplied modular output we use the cleared-denominator equation. If the
two prime factors see different orientations, each divides one of two
positive norms determined entirely by the coefficients. -/

namespace PrimeFactors.CubicRationalFormulaSupport

open CubicBaseAgreement
open private PrimeFactors.AffineCubicRootNorms.divides_norm from PrimeFactors.AffineCubicRootNorms

def eval (U : ℤ × ℤ) (r : ℤ) := U.1+U.2*r
def Represents (N : ℕ) (U V : ℤ × ℤ) (r s : ℤ) := (N:ℤ) ∣ eval U r-s*eval V r

def directPair (U V : ℤ × ℤ) : ℤ × ℤ := (U.1+V.2,U.2-V.1+V.2)
def conjugatePair (U V : ℤ × ℤ) : ℤ × ℤ := (U.1+V.1-V.2,U.2+V.1)
def norm (W : ℤ × ℤ) := W.1^2-W.1*W.2+W.2^2
def directNorm (U V : ℤ × ℤ) := norm (directPair U V)
def conjugateNorm (U V : ℤ × ℤ) := norm (conjugatePair U V)

theorem norm_difference (U V : ℤ × ℤ) :
    conjugateNorm U V = directNorm U V + 3*(U.2*V.1-U.1*V.2) := by
  unfold conjugateNorm directNorm norm conjugatePair directPair
  dsimp only
  ring

theorem norm_nonnegative (W : ℤ × ℤ) : 0≤norm W := by
  unfold norm
  nlinarith only [sq_nonneg W.1,sq_nonneg W.2,sq_nonneg (W.1-W.2)]

theorem norm_zero (W : ℤ × ℤ) : norm W=0 ↔ W=(0,0) := by
  rcases W with ⟨x,y⟩
  change x^2-x*y+y^2=0 ↔ (x,y)=(0,0)
  constructor
  · intro h
    have valley := sq_nonneg (x-y)
    have xz : x^2=0 := by nlinarith only [h,valley,sq_nonneg x,sq_nonneg y]
    have yz : y^2=0 := by nlinarith only [h,valley,sq_nonneg x,sq_nonneg y]
    simp_all
  · rintro ⟨⟩
    norm_num

private theorem cancel_denominator {N : ℕ} {den z : ℤ} (unit : N.Coprime den.natAbs) :
    (N:ℤ)∣z*den ↔ (N:ℤ)∣z := by
  constructor
  · intro divides
    have nat : N∣z.natAbs*den.natAbs := by
      simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr divides
    simpa only [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] using unit.dvd_of_dvd_mul_right nat
  · exact fun h => dvd_mul_of_dvd_left h den

/-- Subtracting `r` with a common denominator and reducing by `r²+r+1`. -/
theorem direct_test {N : ℕ} {U V : ℤ × ℤ} {r s : ℤ} (root : RootAt N r)
    (formula : Represents N U V r s) (unit : N.Coprime (eval V r).natAbs) :
    (N:ℤ)∣eval (directPair U V) r ↔ Agrees N r s := by
  have congr : (N:ℤ)∣eval (directPair U V) r-(s-r)*eval V r := by
    convert dvd_add formula (dvd_mul_of_dvd_right root V.2) using 1
    simp only [eval,directPair]
    ring
  exact (dvd_iff_dvd_of_dvd_sub congr).trans (cancel_denominator unit)

/-- The conjugate branch reduces by the same quadratic and `r³-1`. -/
theorem conjugate_test {N : ℕ} {U V : ℤ × ℤ} {r s : ℤ} (root : RootAt N r)
    (formula : Represents N U V r s) (unit : N.Coprime (eval V r).natAbs) :
    (N:ℤ)∣eval (conjugatePair U V) r ↔ Agrees N (r^2) s := by
  have congr : (N:ℤ)∣eval (conjugatePair U V) r-(s-r^2)*eval V r := by
    convert dvd_add formula (dvd_mul_of_dvd_right root (V.1+V.2*(r-1))) using 1
    simp only [eval,conjugatePair]
    ring
  exact (dvd_iff_dvd_of_dvd_sub congr).trans (cancel_denominator unit)

/-- A zero coefficient norm makes the corresponding orientation global. -/
theorem identities {N : ℕ} {U V : ℤ × ℤ} {r s : ℤ} (root : RootAt N r)
    (formula : Represents N U V r s) (unit : N.Coprime (eval V r).natAbs) :
    (directNorm U V=0 → Agrees N r s) ∧ (conjugateNorm U V=0 → Agrees N (r^2) s) := by
  constructor
  · intro zero
    apply (direct_test root formula unit).mp
    simp only [(norm_zero _).mp zero,eval,zero_mul,add_zero,dvd_zero]
  · intro zero
    apply (conjugate_test root formula unit).mp
    simp only [(norm_zero _).mp zero,eval,zero_mul,add_zero,dvd_zero]

/-- A mixed orientation assigns each prime to a fixed, nonzero coefficient norm. -/
theorem oriented_support {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : p≠3) (q3 : q≠3)
    {U V : ℤ × ℤ} {r s : ℤ} (root : RootAt (p*q) r) (target : RootAt (p*q) s)
    (formula : Represents (p*q) U V r s) (unit : (p*q).Coprime (eval V r).natAbs)
    (same : Agrees p r s) (flipped : Agrees q (r^2) s) :
    0<directNorm U V ∧ 0<conjugateNorm U V ∧ (p:ℤ)∣directNorm U V ∧ (q:ℤ)∣conjugateNorm U V := by
  obtain ⟨rp,rq⟩ := root_factors root
  obtain ⟨sp,sq⟩ := root_factors target
  unfold Represents at formula
  rw [Nat.cast_mul] at formula
  have fp : Represents p U V r s := (dvd_mul_right ..).trans formula
  have fq : Represents q U V r s := (dvd_mul_left ..).trans formula
  have up := unit.coprime_dvd_left (dvd_mul_right p q)
  have uq := unit.coprime_dvd_left (dvd_mul_left q p)
  have enz : directNorm U V≠0 := fun h =>
    (local_choice hq q3 rq sq).mp flipped ((identities rq fq uq).1 h)
  have fnz : conjugateNorm U V≠0 := fun h =>
    (local_choice hp p3 rp sp).mp ((identities rp fp up).2 h) same
  have hitP := (direct_test rp fp up).mpr same
  have hitQ := (conjugate_test rq fq uq).mpr flipped
  exact ⟨lt_of_le_of_ne (norm_nonnegative _) (Ne.symm enz),
    lt_of_le_of_ne (norm_nonnegative _) (Ne.symm fnz),
    PrimeFactors.AffineCubicRootNorms.divides_norm rp hitP,
    PrimeFactors.AffineCubicRootNorms.divides_norm rq hitQ⟩

/-- Every compatible product divides the same positive integer regardless
of the input and output roots. Its positive divisors form a finite set. -/
theorem product_support {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : p≠3) (q3 : q≠3)
    {U V : ℤ × ℤ} {r s : ℤ} (root : RootAt (p*q) r) (target : RootAt (p*q) s)
    (formula : Represents (p*q) U V r s) (unit : (p*q).Coprime (eval V r).natAbs)
    (opposite : Agrees p r s ↔ ¬Agrees q r s) :
    0<directNorm U V*conjugateNorm U V ∧ (p*q:ℤ)∣directNorm U V*conjugateNorm U V := by
  obtain ⟨rp,rq⟩ := root_factors root
  obtain ⟨sp,sq⟩ := root_factors target
  by_cases same : Agrees p r s
  · obtain ⟨posE,posF,pE,qF⟩ := oriented_support hp hq p3 q3 root target formula unit same
      ((local_choice hq q3 rq sq).mpr (opposite.mp same))
    exact ⟨mul_pos posE posF,mul_dvd_mul pE qF⟩
  · have h : p*q=q*p := Nat.mul_comm ..
    have swapped :=
      oriented_support hq hp q3 p3 (h ▸ root) (h ▸ target) (h ▸ formula) (h ▸ unit)
        (by tauto : Agrees q r s) ((local_choice hp p3 rp sp).mpr same)
    obtain ⟨posE,posF,qE,pF⟩ := swapped
    exact ⟨mul_pos posE posF,by simpa only [mul_comm (q:ℤ) p] using mul_dvd_mul qE pF⟩

/-- A nonconstant denominator is a unit on this supplied mixed root pair. -/
theorem control : RootAt 91 9 ∧ RootAt 91 74 ∧
    Represents 91 (-3,3) (2,2) 9 74 ∧ Nat.Coprime 91 (eval (2,2) 9).natAbs ∧
    Agrees 13 9 74 ∧ Agrees 7 (9^2) 74 ∧
    directNorm (-3,3) (2,2)=13 ∧ conjugateNorm (-3,3) (2,2)=49 := by
  unfold Represents
  decide +kernel

/-- Without a unit denominator the cleared equation can support the very
same mixed roots even when one coefficient norm vanishes identically. -/
theorem nonunit_control : Represents 91 (-1,-3) (-2,1) 9 74 ∧
    Nat.gcd 91 (eval (-2,1) 9).natAbs=7 ∧ directNorm (-1,-3) (-2,1)=0 := by
  unfold Represents
  decide +kernel

end PrimeFactors.CubicRationalFormulaSupport
