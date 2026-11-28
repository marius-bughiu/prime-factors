import PrimeFactors.QuotientStripMultiplierSupport
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Every reduced allocation of a square in the first quarter of the Lehman
multiplier range satisfies Legendre's strict inequality for the hidden ratio
of the factors. The numerical multiplier cutoff can be checked from the input. -/
namespace PrimeFactors.QuotientStripEarlyConvergent

open QuotientStripGlobalSquare QuotientStripMultiplierSupport

private theorem force_small {k S p x : ℕ} (kp : 0<k) (hp : 0<p) (early : 4*k+2<S)
    (bound : 16*k*S^2*x^2 ≤ (k*p^2+p*x)*(16*k*S+1)) : 2*x<p := by
  by_contra! bad
  have xp : 0<x := by omega
  have major : k*p^2+p*x ≤ (4*k+2)*x^2 := by
    nlinarith only [Nat.mul_le_mul_left k (Nat.pow_le_pow_left bad 2),Nat.mul_le_mul_right x bad]
  have top : 16*k*S^2 ≤ (4*k+2)*(16*k*S+1) := by
    apply Nat.le_of_mul_le_mul_right (c:=x^2) _ (by positivity)
    nlinarith only [bound.trans (Nat.mul_le_mul_right (16*k*S+1) major)]
  have large : 4*k+2 < 16*k*S := by
    nlinarith only [Nat.mul_le_mul_left (16*k) (show 1≤S by omega),kp]
  nlinarith only [top,large,Nat.mul_le_mul_right (16*k*S) (show 4*k+2+1≤S from early)]

/-- The upper endpoint bounds the allocation error for every positive factor p. -/
theorem quarter_error {p q r k z d a b : ℕ} (hp : 0<p) (early : 4*k+2≤r)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d)
    (weight : a*b=k) (trace : z=a*p+b*q) : 2*b*d<p := by
  have cap := gap_cap win row
  have error := (allocation_gap weight trace row).2
  have scaled : b^2*(p*q) ≤ k*p^2+p*(b*d) := by
    rw [← weight]
    nlinarith only [Nat.mul_le_mul_left (b*p) error]
  have bound : 16*k*(r+1)^2*(b*d)^2 ≤ (k*p^2+p*(b*d))*(16*k*(r+1)+1) := by
    nlinarith only [Nat.mul_le_mul_left (b^2) cap,Nat.mul_le_mul_right (16*k*(r+1)+1) scaled]
  simpa [Nat.mul_assoc] using force_small win.1 hp (by omega : 4*k+2<r+1) bound

/-- Legendre's criterion uses the unknown ratio of the prime factors. -/
theorem convergent_of_gap {p q a b d : ℕ} (hp : 0<p) (hb : 0<b) (co : a.Coprime b)
    (lo : a*p≤b*q+d) (hi : b*q≤a*p+d) (small : 2*b*d<p) :
    ∃ n : ℕ, ((q:ℝ)/p).convergent n = (a:ℚ)/b := by
  let v : ℚ := ⟨(a:ℤ),b,hb.ne',by simpa using co⟩
  have den : v.den=b := rfl
  have cast : (v:ℝ)=(a:ℝ)/b := by rw [Rat.cast_def]; rfl
  obtain ⟨n,hn⟩ := Real.exists_rat_eq_convergent (ξ:=(q:ℝ)/p) (q:=v) (by
    rw [den,cast, div_sub_div _ _ (by exact_mod_cast hp.ne') (by exact_mod_cast hb.ne'), abs_div]
    have P : (0:ℝ)<p := by exact_mod_cast hp
    have B : (0:ℝ)<b := by exact_mod_cast hb
    have low : (a:ℝ)*p≤b*q+d := by exact_mod_cast lo
    have high : (b:ℝ)*q≤a*p+d := by exact_mod_cast hi
    have bound : 2*(b:ℝ)*d<p := by exact_mod_cast small
    rw [abs_of_pos (mul_pos P B)]
    have h : |(q:ℝ)*b-p*a| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    apply (div_le_div_of_nonneg_right h (mul_pos P B).le).trans_lt
    apply (div_lt_div_iff₀ (mul_pos P B) (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_right bound B])
  refine ⟨n, hn.symm.trans ?_⟩
  simpa [v] using v.num_div_den.symm

/-- Every reduced allocation passing the cutoff is a canonical convergent of q/p. -/
theorem quarter_convergent {p q r k z d a b : ℕ} (hp : 0<p) (early : 4*k+2≤r)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) (weight : a*b=k)
    (trace : z=a*p+b*q) (primitive : a.Coprime b) :
    ∃ i : ℕ, ((q:ℝ)/p).convergent i = (a:ℚ)/b := by
  obtain ⟨lo,hi⟩ := allocation_gap weight trace row
  have hb : 0<b := Nat.pos_of_mul_pos_left (weight ▸ win.1)
  exact convergent_of_gap hp hb primitive lo hi (quarter_error hp early win row weight trace)

end PrimeFactors.QuotientStripEarlyConvergent
