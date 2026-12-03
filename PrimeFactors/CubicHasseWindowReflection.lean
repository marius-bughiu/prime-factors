import PrimeFactors.CubicHasseTrinomialBlocks
import Mathlib.Algebra.Polynomial.Expand

/-! Lucas digits and reflection in a single odd prime block for the coefficient
of `X^n` in `(X^2 + 3*X + 3)^n`. -/
namespace PrimeFactors.CubicHasseWindowReflection
open CubicHasseTrinomial CubicHasseTrinomialBlocks Polynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- The actual polynomial fixes the seed at each singular recurrence step. -/
theorem seed (m : ℕ) : T (ZMod p) (p*m) = T (ZMod p) m := by
  let f := quadratic (ZMod p)^m
  have expn : quadratic (ZMod p) ^ (p*m) = f^p := by rw [Nat.mul_comm, pow_mul]
  have frob : frobenius (ZMod p) p = RingHom.id _ := by
    apply RingHom.ext
    intro x
    exact ZMod.pow_card x
  have expand := Polynomial.expand_char p f
  rw [frob, Polynomial.map_id] at expand
  unfold T
  rw [expn, ←expand, coeff_expand_mul' (Fact.out : p.Prime).pos]

theorem lucas (m j : ℕ) (small : j < p) :
    T (ZMod p) (j+p*m) = T (ZMod p) m * T (ZMod p) j := by
  rw [determined (recurrence (R := ZMod p)) m j small, seed]

private theorem nz_cast {k : ℕ} (pos : 0<k) (small : k<p) : (k : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact fun d => Nat.not_le_of_lt small (Nat.le_of_dvd pos d)

/-- Coefficients at equal distances on either side of the middle of a digit block. -/
theorem mirror {h : ℕ} (hp : p=2*h+1) (t : ℕ) (bound : t≤h) :
    T (ZMod p) (h+t) = (-3:ZMod p)^t*T (ZMod p) (h-t) := by
  have half : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (show ((2*h+1 : ℕ) : ZMod p)=0 by rw [←hp, ZMod.natCast_self])
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|(_|k)
    · simp
    · have raw := recurrence (R := ZMod p) h
      rw [half] at raw
      have nz : (h:ZMod p)+1≠0 := by exact_mod_cast nz_cast (p:=p) (k:=h+1) (by omega) (by omega)
      apply mul_left_cancel₀ nz
      linear_combination raw + 3*T (ZMod p) (h-1)*half
    · let d := h-(k+2)
      have hd : h=d+k+2 := by dsimp [d]; omega
      have hc : (h:ZMod p)=(d:ZMod p)+k+2 := by simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod p)) hd
      have A : (h:ZMod p)+k+2= -(d+1:ZMod p) := by linear_combination half - hc
      have B : (h:ZMod p)+k+1= -(d+2:ZMod p) := by linear_combination half - hc
      have C : 2*((h:ZMod p)+k)+3= -(2*d+3:ZMod p) := by linear_combination 2*(half - hc)
      have before := ih k (by omega) (by omega)
      have after := ih (k+1) (by omega) (by omega)
      have hi := step (R := ZMod p) (h+k)
      rw [show h+k+1=h+(k+1) by omega, after, before, show h-(k+1)=d+1 by omega,
        show h-k=d+2 by omega] at hi
      simp only [Nat.cast_add, A, B, C, pow_succ] at hi
      have nz : -((d:ZMod p)+1) ≠ 0 := by
        apply neg_ne_zero.mpr
        exact_mod_cast nz_cast (p:=p) (k:=d+1) (by omega) (by omega)
      apply mul_left_cancel₀ nz
      change -(d+1:ZMod p)*T (ZMod p) (h+(k+2)) = -(d+1:ZMod p)*((-3:ZMod p)^(k+2)*T (ZMod p) d)
      rw [←Nat.add_assoc]
      simp only [pow_succ]
      linear_combination hi - 3*(-3:ZMod p)^k * step (R:=ZMod p) d

/-- This symmetric form includes characteristic three without inverting `-3`. -/
theorem reverse_digit {h : ℕ} (hp : p=2*h+1) (j : ℕ) (small : j<p) :
    (-3:ZMod p)^j*T (ZMod p) (p-1-j) = (-3:ZMod p)^h*T (ZMod p) j := by
  by_cases left : j≤h
  · have eq := mirror hp (h-j) (by omega)
    rw [show h+(h-j)=p-1-j by omega, show h-(h-j)=j by omega] at eq
    rw [eq, ←mul_assoc, ←pow_add, show j+(h-j)=h by omega]
  · have eq := mirror hp (j-h) (by omega)
    rw [show h+(j-h)=j by omega, show h-(j-h)=p-1-j by omega] at eq
    conv_rhs => rw [eq, ←mul_assoc, ←pow_add, show h+(j-h)=j by omega]

end PrimeFactors.CubicHasseWindowReflection
