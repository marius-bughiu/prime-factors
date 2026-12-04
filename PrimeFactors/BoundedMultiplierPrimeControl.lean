import PrimeFactors.ChebyshevSignedOrderControl

/-! A synthetic pair with two distinct 1,011-bit prime divisors of the
predecessors. Each large divisor has a Proth certificate. It then supplies
enough of the order for a second primality certificate for its parent. -/
namespace PrimeFactors.BoundedMultiplierPrimeControl

open ChebyshevSignedOrderControl

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def L : ℕ := 32837*2^995+1
def M : ℕ := 42447*2^995+1
def p : ℕ := 12518*L+1
def q : ℕ := 11286*M+1
def N : ℕ := p*q

theorem L_prime : L.Prime := by
  apply prime_of_half (e:=994) ((3:ZMod L)^32837)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold L
  reduce_mod_char

theorem M_prime : M.Prime := by
  apply prime_of_half (e:=994) ((5:ZMod M)^42447)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold M
  reduce_mod_char

private theorem parent_prime {n F : ℕ} (fPrime : F.Prime) (z : ZMod n)
    (large : 1<n) (bound : n ≤ F^2) (full : z^F=1)
    (unit : Nat.Coprime (z-1).val n) : n.Prime := by
  refine prime_of_partial_order_cover z large fPrime.pos bound (ps:=[F]) ?_ full ?_
  · intro l lp ld
    exact List.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq lp fPrime).mp ld)
  · intro l hl
    have e := List.mem_singleton.mp hl
    subst l
    simpa only [Nat.div_self fPrime.pos, pow_one] using unit

-- The reduction of 2^12518 modulo the candidate.
private def pWitness : ℕ := 100467285807708538967415393831042114712427649878937419929725796295630583685873013247486846528040582027152838089812267866092817156093423694567758593988198477794117972082629299418826473578724581144164454668881830615018506421469156670445000600595891956832945743026521389312665515902968947133243221607265856661747

theorem p_prime : p.Prime := by
  apply parent_prime L_prime (pWitness : ZMod p) (by decide +kernel) (by decide +kernel)
  · unfold pWitness p L
    reduce_mod_char
  · decide +kernel

-- The reduction of 2^11286 modulo the candidate.
private def qWitness : ℕ := 14781818669285428666313799796715799757763500667416004651160574891980637948502384946099098479138849753503898428555859470174120651039153473598754107339039648125684823189444878602828158181365759564799186323201832085390906404581108355216544996881925485633613156303930154051591627179827691571932004258795967009666

theorem q_prime : q.Prime := by
  apply parent_prime M_prime (qWitness : ZMod q) (by decide +kernel) (by decide +kernel)
  · unfold qWitness q M
    reduce_mod_char
  · decide +kernel

theorem ordered : p<q := by decide +kernel

theorem widths : 2^1023 ≤ p ∧ p < 2^1024 ∧ 2^1023 ≤ q ∧ q < 2^1024 ∧
    2^2047 ≤ N ∧ N < 2^2048 := by decide +kernel

theorem sides : (p-1).gcd (q-1)=22 ∧ (p-1)/22=569*L ∧ (q-1)/22=513*M :=
  by decide +kernel

theorem protection : L ∣ p-1 ∧ M ∣ q-1 ∧ ¬L ∣ N-1 ∧ ¬M ∣ N-1 ∧ 2^1010<L ∧ 2^1010<M :=
  by decide +kernel

theorem certified : ExactFactorization N [p,q] := by
  simpa only [N, mul_one] using
    (ExactFactorization.cons p_prime (ExactFactorization.cons q_prime exactFactorization_nil))

end PrimeFactors.BoundedMultiplierPrimeControl
