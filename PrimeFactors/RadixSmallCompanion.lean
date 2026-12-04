import PrimeFactors.RadixDiscriminantRemainder
import Mathlib.Data.Nat.Dist

/-! # The smaller rounded coefficient

For a nonnegative quadratic discriminant the smaller rounded coefficient
is at most the integer square root of the product of the end coefficients.
Moving the larger coefficient down by at most J adds at most J to this cap.
-/
namespace PrimeFactors.RadixSmallCompanion

open RadixDiscriminantRemainder

theorem bound {A S C : ℕ} (nonneg : 4*A*C≤S^2) : lower A S C ≤ (A*C).sqrt := by
  let D := S^2-4*A*C
  let t := D.sqrt
  let u := upper A S C
  let v := lower A S C
  change v ≤ (A*C).sqrt
  have discr : S^2=D+4*(A*C) := by
    rw [←mul_assoc,Nat.sub_add_cancel nonneg]
  have ts : t≤S := (Nat.sqrt_le_sqrt (Nat.sub_le (S^2) (4*A*C))).trans_eq (Nat.sqrt_eq' _)
  have hi : D < (t+1)^2 := Nat.lt_succ_sqrt' _
  have rounding : 2*u ≤ S+t ∧ S+t < 2*(u+1) := by
    change 2*((S+t)/2)≤S+t ∧ S+t<2*((S+t)/2+1)
    omega
  have sum : u+v=S := by change u+(S-u)=S; omega
  have ordered : v≤u := by
    by_contra! no
    have z : t=0 := by omega
    rw [z] at hi
    have zero : D=0 := by norm_num at hi; omega
    have sq : 2∣S^2 := ⟨2*(A*C),by rw [discr,zero]; ring⟩
    obtain ⟨j,hj⟩ := Nat.prime_two.dvd_of_dvd_pow sq
    omega
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le ordered
  have squareCap := Nat.pow_le_pow_left (show t+1≤h+2 by omega) 2
  apply Nat.le_sqrt'.mpr
  by_cases vz : v=0
  · simp [vz]
  · have vp : 1≤v := by omega
    have mul := Nat.mul_le_mul_right h vp
    rw [←sum,hh] at discr
    by_contra! small
    nlinarith

/-- Only downward movement of u can enlarge the companion. -/
theorem corrected_of_le {A S C u J : ℕ} (nonneg : 4*A*C≤S^2)
    (near : upper A S C≤u+J) : S-u≤(A*C).sqrt+J := by
  have h := bound nonneg
  unfold lower at h
  omega

theorem corrected {A S C u J : ℕ} (nonneg : 4*A*C≤S^2)
    (near : Nat.dist u (upper A S C)≤J) : S-u≤(A*C).sqrt+J := by
  apply corrected_of_le nonneg
  have h := Nat.dist_tri_right u (upper A S C)
  omega

/-- Repeated roots attain the integer square-root ceiling. -/
theorem sharp (n : ℕ) : lower 1 (2*n) (n^2) = (1*n^2).sqrt := by
  simp only [lower,upper,one_mul,show (2*n)^2=4*1*n^2 by ring,Nat.sub_self,Nat.sqrt_zero,
    Nat.add_zero,Nat.sqrt_eq',Nat.mul_div_right _ (by decide : 0<2)]
  omega

end PrimeFactors.RadixSmallCompanion
