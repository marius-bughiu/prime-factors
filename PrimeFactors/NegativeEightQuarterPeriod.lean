import PrimeFactors.NegativeEightSquareReading
import PrimeFactors.NegativeEightTamePair

/-! # An integer quarter-period formula for the value at minus eight

Translating the ninth Bernoulli polynomial by half the conductor leaves
the eighth Euler polynomial. A second reflection removes the factor two
when the middle coefficient vanishes. -/

namespace PrimeFactors.NegativeEightQuarterPeriod

open Finset NegativeEightMoments

/-- The homogeneous eighth Euler polynomial, equal to m^8 E₈(a/m) for m≠0. -/
def euler8 (m a : ℤ) : ℤ :=
  a^8 - 4*m*a^7 + 14*m^3*a^5 - 28*m^5*a^3 + 17*m^7*a

theorem half_shift (m a : ℤ) :
    power9 (2*m) a - power9 (2*m) (a+m) = 90*m*euler8 m a := by
  unfold power9 euler8
  ring

theorem reflect_euler (m a : ℤ) : euler8 m (m-a) = euler8 m a := by
  unfold euler8
  ring

/-- Splitting the native period gives a half-integral sum without division by the conductor. -/
theorem twice_value {m : ℕ} (pos : 0<m) (χ : ℕ → ℤ)
    (anti : ∀ a, χ (a+m) = -χ a) :
    2*value (2*m) χ = ((∑ a∈range m, χ a * euler8 m a : ℤ):ℚ) := by
  have split : moment (2*m) χ = 90*(m:ℤ)*(∑ a∈range m, χ a * euler8 m a) := by
    unfold moment
    rw [show 2*m=m+m by omega,sum_range_add,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Nat.add_comm m a,anti]
    push_cast
    rw [←two_mul (m:ℤ)]
    linear_combination (χ a)*half_shift (m:ℤ) (a:ℤ)
  unfold value
  rw [split]
  push_cast
  have nz : (m:ℚ)≠0 := by exact_mod_cast pos.ne'
  field_simp
  ring

/-- One quarter of the complete period suffices when the character is odd under
reflection, reverses sign at the half period, and vanishes at the quarter period. -/
theorem quarter {t : ℕ} (pos : 0<t) (χ : ℕ → ℤ)
    (anti : ∀ a, χ (a+2*t) = -χ a)
    (reflect : ∀ a, a≤4*t → χ (4*t-a)= -χ a)
    (mid : χ t=0) :
    value (4*t) χ = ((∑ a∈range t, χ a * euler8 (2*t) a : ℤ):ℚ) := by
  let m := 2*t
  have symmetry (a : ℕ) (p : 0<a) (le : a≤t) :
      χ (2*t-a)*euler8 m (2*t-a:ℕ) = χ a*euler8 m a := by
    have eq : 4*t-a = (2*t-a)+(2*t) := by omega
    have sign := reflect a (by omega)
    rw [eq,anti,neg_inj] at sign
    rw [sign,Nat.cast_sub (by omega : a≤2*t)]
    change _ * euler8 m ((m:ℤ)-a) = _
    rw [reflect_euler]
  have fold := NegativeEightClassResidue.sum_reflected_range (fun a => χ a*euler8 m a) t
    (by simp [euler8]) (by simp only [mid,zero_mul]) symmetry
  have h := twice_value (by omega : 0<2*t) χ anti
  rw [show 2*(2*t)=4*t by ring] at h
  change (∑ a∈range (2*t),χ a*euler8 (2*t:ℕ) a) = _ at fold
  rw [fold] at h
  dsimp [m] at h
  push_cast at h ⊢
  linarith only [h]

open NegativeEightSquareReading
open private PrimeFactors.NegativeEightClassResidue.odd_eighth from PrimeFactors.NegativeEightClassResidue
open private PrimeFactors.NegativeEightSquareReading.reflection
  PrimeFactors.NegativeEightSquareReading.vanishes from PrimeFactors.NegativeEightSquareReading
open private PrimeFactors.NegativeEightTamePair.anti4 PrimeFactors.NegativeEightTamePair.anti8
  from PrimeFactors.NegativeEightTamePair

private theorem shift_symbol (a k N : ℕ) :
    jacobiSym (a+k*N:ℕ) N = jacobiSym a N := by
  apply jacobiSym.mod_left'
  exact Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])

/-- Both values are ordinary integers, expressed using only N and the two dyadic
characters. The finite formula applies even when the character is imprimitive. -/
theorem native {N : ℕ} (large : 1<N) (one : N%8=1) :
    value (4*N) (twist N false) =
        ((∑ a∈range N, twist N false a * euler8 (2*N) a : ℤ):ℚ) ∧
    value (8*N) (twist N true) =
        ((∑ a∈range (2*N), twist N true a * euler8 (4*N) a : ℤ):ℚ) := by
  constructor
  · apply quarter (by omega)
    · intro a
      change NegativeEightTamePair.c4 _ * _ = -(NegativeEightTamePair.c4 a*_)
      rw [PrimeFactors.NegativeEightTamePair.anti4 one a,shift_symbol,neg_mul]
    · exact PrimeFactors.NegativeEightSquareReading.reflection one false
    · change _ * jacobiSym (N:ℤ) N = 0
      rw [jacobiSym.mod_left,Int.emod_self,jacobiSym.zero_left large,mul_zero]
  · have q := quarter (t:=2*N) (by omega) (twist N true)
    rw [show 2*(2*N)=4*N by ring,show 4*(2*N)=8*N by ring] at q
    push_cast at q ⊢
    rw [show 2*(2*(N:ℤ))=4*(N:ℤ) by ring] at q
    apply q
    · intro a
      change NegativeEightTamePair.c8 _ * _ = -(NegativeEightTamePair.c8 a*_)
      rw [PrimeFactors.NegativeEightTamePair.anti8 one a,shift_symbol,neg_mul]
    · exact PrimeFactors.NegativeEightSquareReading.reflection one true
    · exact PrimeFactors.NegativeEightSquareReading.vanishes N true _ (even_two_mul _)

private theorem odd_product_power {N a : ℤ} (oN : Odd N) (oa : Odd a) : ∃ z:ℤ, N*a^7=2*z+1 :=
  oN.mul (oa.pow (n:=7))

/-- For odd positions the weights already have constant residues on each branch. -/
theorem first_residues {N a : ℤ} (oN : Odd N) (oa : Odd a) :
    16 ∣ euler8 (2*N) a-9 ∧ 32 ∣ euler8 (4*N) a-17 := by
  obtain ⟨z,h⟩ := odd_product_power oN oa
  obtain ⟨v,hv⟩ := PrimeFactors.NegativeEightClassResidue.odd_eighth oa
  constructor
  · refine ⟨2*v-z+7*N^3*a^5-56*N^5*a^3+136*N^7*a-1,?_⟩
    unfold euler8
    linear_combination hv-8*h
  · refine ⟨v-z+28*N^3*a^5-896*N^5*a^3+8704*N^7*a-1,?_⟩
    unfold euler8
    linear_combination hv-16*h

end PrimeFactors.NegativeEightQuarterPeriod
