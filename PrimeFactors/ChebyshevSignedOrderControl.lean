import PrimeFactors.ChebyshevOrbitShapeRealization
import PrimeFactors.PartialOrder

/-! Two synthetic prime divisors for a bounded signed return obstruction.
A single modular-power identity certifies the 2-part of every signed return. -/
namespace PrimeFactors.ChebyshevSignedOrderControl

open ChebyshevOrbitShapeRealization

def r : ℕ := 21*2^128+1
def s : ℕ := 111*2^128+1

/-- If a power of x has the indicated half-order witness, a signed return
of x must be a multiple of 2^e. This works over any commutative ring with
distinct signs, independently of primality. -/
theorem signed_divisor {R : Type*} [CommRing R] {x : R} {a e t : ℕ}
    (different : (-1:R) ≠ 1) (half : (x^a)^(2^e) = -1)
    (hit : x^t=1 ∨ x^t= -1) : 2^e ∣ t := by
  have full : orderOf (x^a) = 2^(e+1) := by
    apply orderOf_eq_prime_pow (p:=2)
    · rwa [half]
    · rw [pow_succ 2, pow_mul, half]; norm_num
  have square : (x^t)^2=1 := hit.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; norm_num)
  have killed : (x^a)^(2*t)=1 := by
    rw [←pow_mul,show a*(2*t)=(t*2)*a by ring,pow_mul,pow_mul,square,one_pow]
  have div := orderOf_dvd_iff_pow_eq_one.mpr killed
  rw [full,pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at div
  exact div

theorem signed_iff (n t : ℕ) :
    Signed n t ↔ (2:ZMod n)^t=1 ∨ (2:ZMod n)^t= -1 := by
  have left : n ∣ 2^t-1 ↔ (2:ZMod n)^t=1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.two_pow_pos t), ← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,eq_comm]
  have right : n ∣ 2^t+1 ↔ (2:ZMod n)^t= -1 := by
    rw [← Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,add_eq_zero_iff_eq_neg]
  exact or_congr left right

/-- A half-order witness gives a prime certificate once the square of the
certified power-of-two order covers the candidate. -/
theorem prime_of_half {n e : ℕ} (a : ZMod n) (large : 1<n) (bound : n ≤ (2^(e+1):ℕ)^2)
    (minus : Nat.Coprime ((-1:ZMod n)-1).val n) (half : a^(2^e) = -1) : n.Prime := by
  apply prime_of_partial_order_cover a large (show 0<(2:ℕ)^(e+1) by positivity) bound (ps:=[2])
  · simpa only [mul_one] using Covers.cons (n:=1) (e+1) Nat.prime_two covers_one
  · rw [pow_succ 2 e,pow_mul,half]
    norm_num
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rwa [pow_succ 2 e,Nat.mul_div_cancel _ (by decide : 0<2),half]

theorem r_prime : r.Prime := by
  apply prime_of_half (e:=127) ((5:ZMod r)^21) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]; unfold r; reduce_mod_char

theorem s_prime : s.Prime := by
  apply prime_of_half (e:=127) ((5:ZMod s)^111) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]; unfold s; reduce_mod_char

theorem width : 2^128 < r ∧ r < s ∧ s < 2^136 ∧ Odd r ∧ Odd s := by decide +kernel

/-- A signed return at either of the two supplied moduli must already have
a gap at least 2^126, even though no exact multiplicative order is assumed. -/
theorem return_divisor {n t : ℕ} (chosen : n=r ∨ n=s) (h : Signed n t) : 2^126 ∣ t := by
  have hit := (signed_iff n t).mp h
  rcases chosen with rfl|rfl
  · exact signed_divisor (a:=21) (by decide +kernel)
      (by rw [←pow_mul]; unfold r; reduce_mod_char) hit
  · exact signed_divisor (a:=111) (by decide +kernel)
      (by rw [←pow_mul]; unfold s; reduce_mod_char) hit

theorem exclude {n t : ℕ} (chosen : n=r ∨ n=s) (pos : 0<t) (small : t≤10^12) :
    ¬Signed n t := fun hit => (Nat.not_dvd_of_pos_of_lt pos
      (small.trans_lt (by decide +kernel : 10^12<2^126))) (return_divisor chosen hit)

end PrimeFactors.ChebyshevSignedOrderControl
