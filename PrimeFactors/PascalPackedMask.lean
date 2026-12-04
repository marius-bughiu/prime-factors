import PrimeFactors.PascalMaskCharacteristics
import PrimeFactors.Certificate

/-! The integer gcd after packing the Pascal unit decisions into a base-b word. -/
namespace PrimeFactors.PascalPackedMask

open Finset Polynomial PascalLucasBlockProduct PascalFieldDenominator
open scoped Polynomial

noncomputable def value (S : Finset ℕ) (b : ℕ) : ℕ := ∑ i ∈ S, b^i

/-- Positions of units are read from the product alone. Column zero supplies
the least significant digit. -/
noncomputable def packed (n b : ℕ) : ℕ := value (PascalValuationBlocks.units n) b

private theorem cast_eval (R : Type*) [CommSemiring R] (S : Finset ℕ) (b : ℕ) :
    (indicator R S).eval (b:R) = (value S b : R) := by
  simp [indicator, value, Polynomial.eval_finset_sum]

private theorem repeated {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (b : ℕ) :
    packed (p*q) b = G p b * value (liveBlocks p q) (b^p) := by
  have h := congrArg (Polynomial.eval (b:ℚ)) (pascal_word (K:=ℚ) hp hq lt)
  rw [cast_eval, Polynomial.eval_mul, expand_eval, ← Nat.cast_pow, cast_eval] at h
  rw [repeatBlock, Polynomial.eval_finset_sum] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  unfold packed G
  exact_mod_cast h

private theorem eval_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (d : ℕ) :
    (G q d).Coprime (value (liveBlocks p q) d) := by
  letI : Fact q.Prime := ⟨hq⟩
  have c := (PascalMaskCharacteristics.integral_coprime ℤ hp hq lt).map (Polynomial.evalRingHom (d:ℤ))
  change IsCoprime ((cyclotomic q ℤ).eval (d:ℤ)) ((indicator ℤ (liveBlocks p q)).eval (d:ℤ)) at c
  apply Nat.isCoprime_iff_coprime.mp
  simpa only [cyclotomic_prime, Polynomial.eval_finset_sum, Polynomial.eval_pow,
    Polynomial.eval_X, cast_eval, G, Nat.cast_sum, Nat.cast_pow] using c

private theorem congr_card (S : Finset ℕ) {b : ℕ} (hb : 1 ≤ b) (p : ℕ) :
    value S (b^p) ≡ S.card [MOD b-1] := by
  have one : (b : ZMod (b-1)) = 1 := by
    calc
      _ = ((b-1:ℕ) : ZMod (b-1))+1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          congrArg (Nat.cast : ℕ → ZMod (b-1)) (show b=(b-1)+1 by omega)
      _ = 1 := by simp
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp [value, one]

/-- Only the repeated block and a gcd with the number of live blocks remain.
The evaluation step uses integral Bézout coefficients. -/
theorem gcd_packed {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (hb : 2 ≤ b) :
    (packed (p*q) b).gcd (b^(p*q)-1) = G p b * (b-1).gcd (liveBlocks p q).card := by
  have pos : 1 ≤ b^p := Nat.one_le_pow _ _ (by omega)
  have factor : b^(p*q)-1 = G p b * ((b-1)*G q (b^p)) := by
    rw [← mul_assoc, show G p b*(b-1) = b^p-1 from geom_sum_mul_of_one_le (by omega) _,
      Nat.mul_comm (b^p-1), show G q (b^p)*(b^p-1) = (b^p)^q-1 from geom_sum_mul_of_one_le pos _, pow_mul]
  rw [repeated hp hq lt, factor, Nat.gcd_mul_left,
    (eval_coprime hp hq lt (b^p)).gcd_mul_right_cancel_right,
    (congr_card (liveBlocks p q) (by omega : 1 ≤ b) p).gcd_eq, Nat.gcd_comm]

/-- The packed binary gcd is the Mersenne number determined by the smaller prime. -/
theorem binary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    (packed (p*q) 2).gcd (2^(p*q)-1) = 2^p-1 := by
  rw [gcd_packed hp hq lt (by decide : 2 ≤ 2)]
  simpa using geom_sum_mul_of_one_le (by decide : 1 ≤ (2:ℕ)) p

/-- Positive reduced denominator of the periodic binary word as a 2-adic
rational number. -/
theorem reduced_binary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    (2^(p*q)-1) / ((packed (p*q) 2).gcd (2^(p*q)-1)) = G q (2^p) := by
  have pos : 1 < (2:ℕ)^p := Nat.one_lt_pow hp.ne_zero (by decide)
  have period : 2^(p*q)-1 = G q (2^p)*(2^p-1) := by
    rw [pow_mul]
    exact (geom_sum_mul_of_one_le pos.le q).symm
  rw [binary hp hq lt, period, Nat.mul_div_cancel _ (by omega)]

/-- The last column is a unit. The ordinary explicit binary integer therefore
has exactly n bits, regardless of the sparsity of the inner columns. -/
theorem binary_width {n : ℕ} (hn : 0 < n) :
    2^(n-1) ≤ packed n 2 ∧ packed n 2 < 2^n := by
  have hit : n-1 ∈ PascalValuationBlocks.units n := by
    simp [PascalValuationBlocks.units, show n-1 < n by omega]
  have cap : packed n 2 ≤ G n 2 := by
    unfold packed value G
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    exact fun i hi => (mem_filter.mp hi).1
  have full : G n 2 = 2^n-1 := by
    simpa [G] using geom_sum_mul_of_one_le (by decide : 1 ≤ (2:ℕ)) n
  exact ⟨single_le_sum (f:=fun i => 2^i) (fun _ _ => Nat.zero_le _) hit,
    cap.trans_lt (full ▸ Nat.sub_lt (pow_pos (by decide) _) (by decide))⟩

/-- Every prime divisor of the repeated-block factor is either p itself at
base 1 modulo p, or a modulus at which the base has exact order p. -/
theorem prime_shape {p ℓ b : ℕ} (hp : p.Prime) (hl : ℓ.Prime) (hb : 1 ≤ b) (hd : ℓ ∣ G p b) :
    (ℓ = p ∧ ℓ ∣ b-1) ∨ (orderOf (b : ZMod ℓ) = p ∧ p ∣ ℓ-1 ∧ p < ℓ) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact ℓ.Prime := ⟨hl⟩
  have zero := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr hd
  simp only [G, Nat.cast_sum, Nat.cast_pow] at zero
  by_cases one : (b : ZMod ℓ) = 1
  · rw [one] at zero
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at zero
    refine Or.inl ⟨(Nat.prime_dvd_prime_iff_eq hl hp).mp ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero), ?_⟩
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Nat.cast_sub hb, Nat.cast_one, one, sub_self]
  · have eq := geom_sum_mul (b : ZMod ℓ) p
    rw [zero, zero_mul] at eq
    have pow1 := sub_eq_zero.mp eq.symm
    have order := orderOf_eq_prime pow1 one
    have nz : (b : ZMod ℓ) ≠ 0 := fun h => by simp [h, zero_pow hp.ne_zero] at pow1
    have div := ZMod.orderOf_dvd_card_sub_one nz
    rw [order] at div
    have bound := Nat.le_of_dvd (show 0 < ℓ-1 by have := hl.one_lt; omega) div
    exact Or.inr ⟨order, div, bound.trans_lt (Nat.sub_lt hl.pos (by decide))⟩

/-- Smooth moduli retain none of the binary common divisor, even if the
smooth modulus itself is very large. -/
theorem binary_smooth {p m : ℕ} (hp : p.Prime)
    (smooth : ∀ ℓ, ℓ.Prime → ℓ ∣ m → ℓ ≤ p) : (2^p-1).Coprime m := by
  apply Nat.coprime_of_dvd
  intro ℓ hl factor hm
  have binaryG : G p 2 = 2^p-1 := by
    simpa [G] using geom_sum_mul_of_one_le (by decide : 1 ≤ (2:ℕ)) p
  rw [← binaryG] at factor
  rcases prime_shape hp hl (by decide : 1 ≤ (2:ℕ)) factor with ⟨_,bad⟩ | ⟨_,_,big⟩
  · exact hl.not_dvd_one bad
  · exact (lt_irrefl p) (big.trans_le (smooth ℓ hl hm))

/-- Odd Mersenne exponents enforce the stronger modulus 2p in the congruence
on every prime divisor. -/
theorem binary_prime {p ℓ : ℕ} (hp : p.Prime) (odd : Odd p) (hl : ℓ.Prime)
    (hd : ℓ ∣ 2^p-1) : 2*p ∣ ℓ-1 ∧ 2*p < ℓ := by
  have binaryG : G p 2 = 2^p-1 := by
    simpa [G] using geom_sum_mul_of_one_le (by decide : 1 ≤ (2:ℕ)) p
  rw [← binaryG] at hd
  rcases prime_shape hp hl (by decide : 1 ≤ (2:ℕ)) hd with ⟨_,bad⟩ | ⟨_,dv,big⟩
  · exact (hl.not_dvd_one bad).elim
  have hlodd := hl.odd_of_ne_two (by have := hp.two_le; omega)
  obtain ⟨a, ha⟩ := hlodd
  have even : 2 ∣ ℓ-1 := ⟨a, by omega⟩
  have both := odd.coprime_two_left.mul_dvd_of_dvd_of_dvd even dv
  exact ⟨both, (Nat.le_of_dvd (show 0 < ℓ-1 by have := hl.one_lt; omega) both).trans_lt
    (Nat.sub_lt hl.pos (by decide))⟩

/-- No positive modulus of at most the factor bit width retains a binary
common prime: the stronger cutoff m ≤ 2p works for every odd p. -/
theorem small_binary_modulus {p m : ℕ} (hp : p.Prime) (odd : Odd p)
    (positive : 0 < m) (small : m ≤ 2*p) : (2^p-1).Coprime m := by
  apply Nat.coprime_of_dvd
  intro ℓ hl hd hm
  exact (not_lt_of_ge ((Nat.le_of_dvd positive hm).trans small)) (binary_prime hp odd hl hd).2

/-- In the balanced odd case even the product itself shares no divisor with
the binary packed gcd. -/
theorem balanced_projection {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : Odd p)
    (lt : p < q) (band : q ≤ 2*p) :
    ((packed (p*q) 2).gcd (2^(p*q)-1)).Coprime (p*q) := by
  rw [binary hp hq lt]
  apply Nat.coprime_of_dvd
  intro ℓ hl hd factor
  have big := (binary_prime hp odd hl hd).2
  rcases hl.dvd_mul.mp factor with dp | dq
  · have eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp dp
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq hl hq).mp dq
    omega

/-- This tests a divisor of the actual period modulus. An unrelated small
modulus may divide the numerator for other reasons. -/
theorem smooth_period {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (period : m ∣ 2^(p*q)-1) (smooth : ∀ ℓ, ℓ.Prime → ℓ ∣ m → ℓ ≤ p) :
    (packed (p*q) 2).gcd m = 1 := by
  have original := congrArg (fun x => Nat.gcd x m) (binary hp hq lt)
  simpa only [Nat.gcd_assoc, Nat.gcd_eq_right period, (binary_smooth hp smooth).gcd_eq_one] using original

/-- The control lies outside the balanced ratio. Its expected factors are
certified separately from the packed-mask computation. -/
theorem control : ExactFactorization 517 [11,47] ∧ (packed 517 2).gcd (2^517-1) = 2047 := by
  refine ⟨by norm_num [ExactFactorization], ?_⟩
  rw [show 517=11*47 by decide, binary (by decide : Nat.Prime 11) (by decide : Nat.Prime 47) (by decide)]
  decide

end PrimeFactors.PascalPackedMask
