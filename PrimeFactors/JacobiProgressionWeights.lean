import PrimeFactors.NegativeEightTamePair

/-! # One Jacobi prefix scan for every dyadic progression weight

A displacement by the common stride changes the first moment by one
complete-period multiple of the initial symbol. The first weight is
zero, so all weights on the dyadic grid are ordinary prefix sums. -/

namespace PrimeFactors.JacobiProgressionWeights

open Finset NegativeEightTamePair

noncomputable def prefixSum (N x : ℕ) : ℤ := ∑ s∈range x, jacobiSym s N

/-- Ceiling of iN/U, written in naturals. -/
def endpoint (N U i : ℕ) := (i*N+U-1)/U

/-- Displacement above iN of the next multiple of U. -/
def label (N U i : ℕ) := U*endpoint N U i-i*N

private theorem bracket (N U i : ℕ) (up : 0<U) :
    i*N ≤ U*endpoint N U i ∧ U*endpoint N U i < i*N+U := by
  unfold endpoint
  have hi := Nat.div_mul_le_self (i*N+U-1) U
  have lo := Nat.lt_mul_div_succ (i*N+U-1) up
  rw [Nat.mul_succ] at lo
  rw [Nat.mul_comm _ U] at hi
  omega

theorem label_lt (N U i : ℕ) (up : 0<U) : label N U i<U := by
  unfold label
  have := bracket N U i up
  omega

theorem label_identity (N U i : ℕ) (up : 0<U) : U*endpoint N U i=i*N+label N U i := by
  unfold label
  have := bracket N U i up
  omega

private theorem shift_first (f : ℕ → ℤ) (N : ℕ) (ends : f N=f 0)
    (mass : ∑ t∈range N,f t=0) :
    (∑ t∈range N, (t:ℤ)*f (t+1))=(∑ t∈range N, (t:ℤ)*f t)+N*f 0 := by
  have sum := (sum_range_succ' f N).symm.trans (sum_range_succ f N)
  have weighted := (sum_range_succ' (fun t => (t:ℤ)*f t) N).symm.trans
    (sum_range_succ (fun t => (t:ℤ)*f t) N)
  simp only [ends,mass] at sum
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sum_add_distrib,Nat.cast_zero,
    zero_mul,add_zero,ends] at weighted
  linarith only [sum,weighted]

private theorem tame_eq {N x y : ℕ} (eq : x≡y [MOD N]) : jacobiSym x N=jacobiSym y N :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr eq)

/-- Works for any stride coprime to the odd nonsquare modulus. -/
theorem shift {N U : ℕ} (odd : Odd N) (ns : ¬IsSquare N) (cop : N.Coprime U) (j : ℕ) :
    weightAt U N (j+U)=weightAt U N j + N*jacobiSym j N := by
  let f (t : ℕ) := jacobiSym (j+U*t:ℕ) N
  have ends : f N=f 0 := by apply tame_eq; simp [Nat.ModEq]
  have mass : ∑ t∈range N,f t=0 := progression_zero_of_coprime cop odd ns j
  have h := shift_first f N ends mass
  unfold f at h
  simpa only [weightAt,Nat.mul_succ,Nat.mul_zero,Nat.add_zero,Nat.add_right_comm j U,Nat.add_assoc]
    using h

theorem weight_mod {N U a b : ℕ} (eq : a≡b [MOD N]) : weightAt U N a=weightAt U N b := by
  unfold weightAt
  apply sum_congr rfl
  intro t _
  exact congrArg ((t:ℤ)*·) (tame_eq (eq.add_right (U*t)))

theorem anchor {N U : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (cop : N.Coprime U) :
    weightAt U N 0=0 := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have large : 1<N := by
    by_contra! h
    have eq : N=1 := by omega
    exact ns (eq ▸ ⟨1,by decide⟩)
  have moved := shift odd ns cop 0
  have opposite := weightAt_neg cop one ns (Nat.zero_le U)
  simp only [zero_add,Nat.cast_zero,jacobiSym.zero_left large,mul_zero,add_zero] at moved
  rw [Nat.sub_zero] at opposite
  omega

theorem at_step {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (x : ℕ) :
    weightAt (2^k) N (2^k*x) = N*prefixSum N x := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have cop := (Nat.coprime_two_right.mpr odd).pow_right k
  have two : jacobiSym 2 N=1 := by
    rw [jacobiSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [one,show N%2=1 by omega]
  induction x with
  | zero => simpa [prefixSum] using anchor one ns cop
  | succ x ih =>
    rw [Nat.mul_succ,shift odd ns cop,ih]
    simp only [prefixSum,sum_range_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,
      jacobiSym.pow_left,two,one_pow,one_mul,mul_add]

/-- As i increases, the endpoints increase from zero to at most N.
The corresponding displacement labels give the required progression weights. -/
theorem ordered_weight {N k i : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (_hi : i<2^k) :
    weightAt (2^k) N (label N (2^k) i)=(N:ℤ)*prefixSum N (endpoint N (2^k) i) := by
  rw [←at_step one ns (k:=k)]
  apply weight_mod
  rw [label_identity N _ i (by positivity)]
  simp [Nat.ModEq]

end PrimeFactors.JacobiProgressionWeights
