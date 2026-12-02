import PrimeFactors.OddPrefixSineWave

/-! # Exact even cosine moments on a finite prime grid -/

namespace PrimeFactors.OddGridCosineMoment
open Finset OddPrefixSineWave
open scoped ComplexConjugate

private noncomputable def cosine {l : ℕ} [NeZero l] (x : ZMod l) : ℝ := (ZMod.stdAddChar x).re

private theorem unit_circle {l : ℕ} [NeZero l] (x : ZMod l) : 1-sine x^2 = cosine x^2 := by
  have n : Complex.normSq (ZMod.stdAddChar x) = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [ZMod.stdAddChar_apply]
  unfold sine cosine
  rw [Complex.normSq_apply] at n
  linarith

private theorem cosine_pair {l : ℕ} [NeZero l] (x : ZMod l) :
    (2:ℂ)*(cosine x:ℂ)=ZMod.stdAddChar x+ZMod.stdAddChar (-x) := by
  rw [←conjugate]
  apply Complex.ext <;> simp [cosine,Complex.mul_re,Complex.mul_im]; ring

private theorem term {l m : ℕ} [Fact l.Prime] (large : 2*m < l) (a : (ZMod l)ˣ)
    {k : ℕ} (hk : k≤2*m) :
    ∑ t : ZMod l, ZMod.stdAddChar (t*a.val)^k * ZMod.stdAddChar (-(t*a.val))^(2*m-k) =
      if k=m then (l:ℂ) else 0 := by
  let d : ZMod l := (k:ZMod l)-(↑(2*m-k : ℕ):ZMod l)
  have dn : d=0 ↔ k=m := by
    change (k:ZMod l)-(↑(2*m-k : ℕ):ZMod l)=0 ↔ _
    rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt (by omega : k<l),
      Nat.mod_eq_of_lt (by omega : 2*m-k<l)]
    omega
  calc
    _ = ∑t : ZMod l,ZMod.stdAddChar (t*(d*a.val)) := by
      apply sum_congr rfl
      intro t _
      simp only [←AddChar.map_nsmul_eq_pow,←AddChar.map_add_eq_mul,nsmul_eq_mul,d]
      congr 1
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l),ZMod.card]
      simp only [mul_eq_zero,a.ne_zero,or_false,dn]
      split_ifs <;> simp

/-- At every unit dilation the complete sum of (1−sine²)^m is exactly
the central binomial coefficient times l/4^m, for 2m below the modulus. -/
theorem moment {l m : ℕ} [Fact l.Prime] (large : 2*m < l) (a : (ZMod l)ˣ) :
    (4:ℝ)^m * (∑t : ZMod l,(1-sine (t*a.val)^2)^m) = (l:ℝ)*((2*m).choose m : ℕ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [mul_sum]
  calc
    _ = ∑ t : ZMod l, (ZMod.stdAddChar (t*a.val)+ZMod.stdAddChar (-(t*a.val)))^(2*m) := by
      apply sum_congr rfl
      intro t _
      have h:=congrArg Complex.ofReal (unit_circle (t*a.val))
      push_cast at h
      rw [←cosine_pair,pow_mul,mul_pow,h]
      ring
    _ = _ := by
      simp_rw [add_pow]
      rw [sum_comm]
      have h (k : ℕ) (hk : k∈range (2*m+1)) :
          (∑t : ZMod l,ZMod.stdAddChar (t*a.val)^k*ZMod.stdAddChar (-(t*a.val))^(2*m-k)*((2*m).choose k : ℕ)) =
            if k=m then (l:ℂ)*((2*m).choose m : ℕ) else 0 := by
        rw [←sum_mul,term large a (by simpa only [mem_range,Nat.lt_succ_iff] using hk)]
        split_ifs with eq
        · rw [eq]
        · simp
      rw [sum_congr rfl h]
      simp [show m<2*m+1 by omega]

end PrimeFactors.OddGridCosineMoment
