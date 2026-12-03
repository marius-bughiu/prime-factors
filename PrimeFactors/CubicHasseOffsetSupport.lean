import PrimeFactors.CubicHasseSupport

/-! A central coefficient and the nearby lower coefficients all have
publicly detectable empty intervals in their translation exponents. -/
noncomputable section
namespace PrimeFactors.CubicHasseOffsetSupport
open Polynomial
open scoped Polynomial

private theorem successive {R : Type*} [CommRing R] (G : R[X]) (k j : ℕ) :
    (hasseDeriv k G).coeff (j+1)*(j+1)=(k+1)*(hasseDeriv (k+1) G).coeff j := by
  have eq:=congrArg (fun L : R[X]→ₗ[R]R[X] => (L G).coeff j) (hasseDeriv_comp (R:=R) 1 k)
  dsimp only [LinearMap.comp_apply,LinearMap.smul_apply] at eq
  rw [hasseDeriv_one',coeff_derivative,Nat.choose_one_right,Nat.add_comm 1 k,nsmul_eq_mul,
    ←C_eq_natCast,coeff_C_mul,Nat.cast_add,Nat.cast_one] at eq
  exact eq

/-- A nonzero translation coefficient at exponent j>s of the (N-1-s)th
Hasse derivative requires a nonunit in j-s,...,j. The polynomial being
differentiated may be arbitrary. -/
theorem window {N s k j : ℕ} (size : k+s+1=N) (beyond : s<j)
    (clear : ∀ i≤s,(j-i).Coprime N) (G : (ZMod N)[X]) : (hasseDeriv k G).coeff j=0 := by
  induction s generalizing k j with
  | zero =>
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have unit : IsUnit ((j+1:ℕ):ZMod N):=(ZMod.isUnit_iff_coprime ..).mpr (by simpa using clear 0 (by omega))
    apply unit.mul_left_eq_zero.mp
    rw [Nat.cast_add,Nat.cast_one,successive,←Nat.cast_one,←Nat.cast_add,show k+1=N by omega,ZMod.natCast_self,zero_mul]
  | succ s ih =>
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have unit : IsUnit ((j+1:ℕ):ZMod N):=(ZMod.isUnit_iff_coprime ..).mpr (by simpa using clear 0 (by omega))
    apply unit.mul_left_eq_zero.mp
    have sub (i : ℕ) (le : i≤s) : (j-i).Coprime N := by
      simpa only [Nat.succ_sub_succ_eq_sub] using clear (i+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one,successive,ih (k:=k+1) (j:=j) (by omega) (by omega) sub,mul_zero]

/-- Every positive integer in the indicated window is strictly below N.
If the coefficient survives, inspecting their ordinary gcds already finds
a proper divisor without using the coefficient value. -/
theorem witness {N s k j : ℕ} (size : k+s+1=N) (beyond : s<j) (short : j<N)
    (G : (ZMod N)[X]) (survives : (hasseDeriv k G).coeff j≠0) :
    ∃ i≤s,1<(j-i).gcd N ∧ (j-i).gcd N<N := by
  by_contra! no
  apply survives (window size beyond _ G)
  intro i le
  have cap:=Nat.gcd_le_left N (show 0<j-i by omega)
  have low:=Nat.gcd_pos_of_pos_left N (show 0<j-i by omega)
  change (j-i).gcd N=1
  by_contra h
  have := no i le (by omega)
  omega

end PrimeFactors.CubicHasseOffsetSupport
