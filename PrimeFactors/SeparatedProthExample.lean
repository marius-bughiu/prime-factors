import PrimeFactors.PartialOrder
import PrimeFactors.SeparatedMidpointByteCost

/-! # A chosen 2,048-bit product witnessing the midpoint lower bound

The fixed coefficients were selected to make both prime certificates short.
The construction starts from the two factors. -/

namespace PrimeFactors.SeparatedProthExample

set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def p : ℕ := 42127*2^1008+1

theorem p_prime : p.Prime := by
  let z : ZMod p := 3^42127
  have half : z^(2^1007) = -1 := by
    dsimp only [z]
    rw [←pow_mul]
    unfold p
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^1008) (by decide +kernel) (by positivity)
    (by decide +kernel) (ps:=[2])
  · simpa only [mul_one] using Covers.cons (n:=1) 1008 Nat.prime_two covers_one
  · rw [show (2:ℕ)^1008=2^1007*2 by decide +kernel,pow_mul,half]
    norm_num
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rw [show (2:ℕ)^1008/2=2^1007 by decide +kernel,half]
    decide +kernel

def q : ℕ := 61875*2^1008+1

theorem q_prime : q.Prime := by
  let z : ZMod q := 7^61875
  have half : z^(2^1007) = -1 := by
    dsimp only [z]
    rw [←pow_mul]
    unfold q
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^1008) (by decide +kernel) (by positivity)
    (by decide +kernel) (ps:=[2])
  · simpa only [mul_one] using Covers.cons (n:=1) 1008 Nat.prime_two covers_one
  · rw [show (2:ℕ)^1008=2^1007*2 by decide +kernel,pow_mul,half]
    norm_num
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rw [show (2:ℕ)^1008/2=2^1007 by decide +kernel,half]
    decide +kernel

theorem intervals : 10*2^1020<p ∧ p≤11*2^1020 ∧ 15*2^1020<q ∧ q<16*2^1020 ∧
    p%256=1 ∧ q%256=1 := by decide +kernel

theorem sample : 2^2047≤p*q ∧ p*q<2^2048 ∧
    2^1010<(SeparatedMidpointByteCost.survivors p q).card :=
  SeparatedMidpointByteCost.full_width (by exact Nat.odd_iff.mpr (by decide +kernel))
    (by exact Nat.odd_iff.mpr (by decide +kernel)) intervals.1 intervals.2.1
    intervals.2.2.1 intervals.2.2.2.1

/-- Both prime factors are supplied when constructing this example. -/
theorem certified_pair : p.Prime ∧ q.Prime ∧ p<q := ⟨p_prime,q_prime,by decide +kernel⟩

end PrimeFactors.SeparatedProthExample
