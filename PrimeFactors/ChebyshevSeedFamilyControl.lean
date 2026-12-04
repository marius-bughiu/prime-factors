import PrimeFactors.ChebyshevSignedOrderControl

/-! # A constructed prime pair with a shared predecessor divisor

The common divisor `G` satisfies `2^520*r ∣ G`, `s ∣ 3*G+2` and
`t ∣ 5*G+2`. Start at the first simultaneous solution at least `3*2^1020`
and advance 273141 periods. The factors were constructed as `3*G+1` and
`5*G+1`; the certificates below check both for primality.
-/

namespace PrimeFactors.ChebyshevSeedFamilyControl

open ChebyshevOrbitShapeRealization ChebyshevSignedOrderControl

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def t : ℕ := 123*2^128+1

theorem t_prime : t.Prime := by
  apply prime_of_half (e:=127) ((7:ZMod t)^123)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold t
  reduce_mod_char

theorem t_return_divisor {k : ℕ} (hit : Signed t k) : 2^126 ∣ k := by
  apply signed_divisor (a:=123) (by decide +kernel : (-1:ZMod t)≠1) _ ((signed_iff t k).mp hit)
  rw [←pow_mul]
  unfold t
  reduce_mod_char

def G : ℕ := 33706746278668423269924482918629176877525897311058129160645284708452317695900033656702493312090190995241841080671422401489433703342382074636067772247389004600582121216297307697424290976382461543250529877322473307239647952690036806694550986097594360736893142390330098666011528930223171878319796936386176614400

def p : ℕ := 3*G+1

def q : ℕ := 5*G+1

def N : ℕ := p*q

theorem p_prime : p.Prime := by
  apply prime_of_half (e:=519) ((11:ZMod p)^((p-1)/2^520))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold p G
  reduce_mod_char

theorem q_prime : q.Prime := by
  apply prime_of_half (e:=519) ((3:ZMod q)^((q-1)/2^520))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←pow_mul]
  unfold q G
  reduce_mod_char

theorem ordered : p<q := by decide +kernel

theorem widths : 2^1023 ≤ p ∧ p < 2^1024 ∧ 2^1023 ≤ q ∧ q < 2^1024 ∧
    2^2047 ≤ N ∧ N < 2^2048 := by decide +kernel

theorem common_divisor : 2^520*r ∣ G ∧ (p-1).gcd (q-1)=G := by decide +kernel

theorem progressions : r ∣ p-1 ∧ s ∣ p+1 ∧ r ∣ q-1 ∧ t ∣ q+1 := by decide +kernel

/-- This factor list was supplied by the common-divisor construction. -/
theorem certified : ExactFactorization N [p,q] := by
  simpa only [N, mul_one] using
    (ExactFactorization.cons p_prime (ExactFactorization.cons q_prime exactFactorization_nil))

end PrimeFactors.ChebyshevSeedFamilyControl
