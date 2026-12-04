import PrimeFactors.ChebyshevSignedOrderControl

/-! # A constructed 2,048-bit Chebyshev control

The supplied prime factors lie in the same CRT class. With
`a = 2^600 r`, `M = a s`, let `z` be the least nonnegative solution of
`z = 1 mod a`, `z = -1 mod s`. Starting at the first progression terms
at least `13 * 2^1020` and `15 * 2^1020`, advance 614 and 553 steps
respectively. The two modular witnesses certify these chosen terms.
-/

namespace PrimeFactors.ChebyshevLargeSeedControl

open ChebyshevSignedOrderControl

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def p : ℕ := 146062567207563167503006046751608259606460630227170091573148911194526961465572507310696972752985228950866755850469797820720404466434057353961272893874454470512543405399497274494338852460018784330613802418169584904696973260561684740814030289619302803716405107679362280798759894523649481570287415816834594635777

def q : ℕ := 168533731393342116349622361636471068776685342395763428025426706279782910245295249730491681190638831731470026202329033850369075392646185868533010744225038066241038148225629402323014379920028803331892180473402558869859460203435388132349947362651297289457468522082606920052158936361190821448895035055275780341761

def N : ℕ := p*q

/-- An order of `2^600` suffices to certify both inputs. -/
private theorem prime_of_half {n : ℕ} (a : ZMod n) (large : 1<n) (bound : n ≤ (2^600:ℕ)^2)
    (unit : Nat.Coprime ((-1:ZMod n)-1).val n) (half : a^(2^599) = -1) : n.Prime := by
  apply prime_of_partial_order_cover a large (show 0<(2:ℕ)^600 by positivity) bound (ps:=[2])
  · simpa only [mul_one] using Covers.cons (n:=1) 600 Nat.prime_two covers_one
  · rw [show (2:ℕ)^600=2^599*2 by decide +kernel,pow_mul,half]
    norm_num
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rwa [show (2:ℕ)^600/2=2^599 by decide +kernel,half]

theorem p_prime : p.Prime := by
  apply prime_of_half ((3:ZMod p)^((p-1)/2^600))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold p
  reduce_mod_char

theorem q_prime : q.Prime := by
  apply prime_of_half ((7:ZMod q)^((q-1)/2^600))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold q
  reduce_mod_char

theorem ordered : p<q := by decide +kernel

theorem widths : 2^1023 ≤ p ∧ p < 2^1024 ∧ 2^1023 ≤ q ∧ q < 2^1024 ∧
    2^2047 ≤ N ∧ N < 2^2048 := by decide +kernel

theorem progressions : 2^600*r ∣ p-1 ∧ s ∣ p+1 ∧ 2^600*r ∣ q-1 ∧ s ∣ q+1 := by
  decide +kernel

/-- The factor list was supplied by the construction. -/
theorem certified : ExactFactorization N [p,q] := by
  simpa only [N, mul_one] using
    (ExactFactorization.cons p_prime (ExactFactorization.cons q_prime exactFactorization_nil))

end PrimeFactors.ChebyshevLargeSeedControl
