import PrimeFactors.VariableWheelCutoff
import PrimeFactors.SumIntervalExclusion

/-!
# Recovering the factor sum from modular adjacent-prefix readings

Each integer prefix can be supplied modulo a public odd modulus. The product
also fixes the factor sum modulo four. The decoder subtracts the public lower
endpoint in both residue classes, reconstructs the offset by CRT, and solves
the factor quadratic. For 1,024-bit primes each residue fits in 1,019 bits.
The existing folded evaluator in `VariableWheelCutoff.prefix_rows` still spans
at least 2^1023−1 rows. Its unique changed endpoint is the smaller prime.
-/

namespace PrimeFactors.ModularDivisorPrefix
open Finset DivisorAliasInterval
set_option exponentiation.threshold 8192

/-- Integer value of the polynomial prefix at the unit root. -/
noncomputable def prefixValue (D : ℕ) : ℕ := ∑ n ∈ Icc 2 D, (coeff n).toNat

theorem unit_root (D : ℕ) : (prefixValue D : ℂ) = gridPolynomial D 1 1 := by
  simp only [prefixValue, gridPolynomial, one_mul, one_pow, mul_one, Nat.cast_sum]
  apply sum_congr rfl
  intro n hn
  rw [DivisorFourierSupport.coeff_pairs (mem_Icc.mp hn).1]
  simp only [Int.toNat_natCast, Int.cast_natCast]

private theorem jump {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    prefixValue (p*q) = prefixValue (p*q-1) + (p+q) := by
  have enough : 2 ≤ p*q := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have split := sum_Icc_succ_top (show 2 ≤ p*q-1+1 by omega) (fun n => (coeff n).toNat)
  rw [show p*q-1+1=p*q by omega, coeff_semiprime hp hq lt.ne] at split
  simpa only [prefixValue, ←Nat.cast_add, Int.toNat_natCast] using split

/-- Modular subtraction returns the least nonnegative representative, including
when the upper prefix has the smaller residue. -/
def difference (m x y : ℕ) : ℕ := (x%m+m-y%m)%m

private theorem difference_correct {m x y d : ℕ} (mp : 0<m) (rel : Nat.ModEq m x (y+d)) :
    Nat.ModEq m d (difference m x y) := by
  let d' := x%m+m-y%m
  have fits : y%m ≤ x%m+m := (Nat.mod_lt _ mp).le.trans (Nat.le_add_left ..)
  have eq : y%m+d' = x%m+m := Nat.add_sub_of_le fits
  have both : Nat.ModEq m (y%m+d') (y+d) := by
    rw [eq]
    exact Nat.add_modEq_right.trans ((Nat.mod_modEq x m).trans rel)
  have same : Nat.ModEq m d' d := (Nat.mod_modEq y m).add_left_cancel both
  exact same.symm.trans (Nat.mod_modEq d' m).symm

/-- Since every odd residue is its own inverse modulo four, at most three
copies of m need to be added to b to select the correct class. -/
def combine (m r b : ℕ) := b+m*((difference 4 r b * (m%4))%4)

private theorem combine_spec {m : ℕ} (cop : Nat.Coprime 4 m) (r b : ℕ) :
    Nat.ModEq 4 (combine m r b) r ∧ Nat.ModEq m (combine m r b) b := by
  have table : ∀ a c d : Fin 4, a.val.Coprime 4 →
      (d.val+a.val*((difference 4 c.val d.val * a.val)%4))%4 = c.val := by decide +kernel
  have cm : (m%4).Coprime 4 := (Nat.mod_modEq m 4).gcd_eq.trans cop.symm
  have t := table ⟨m%4,Nat.mod_lt _ (by decide)⟩ ⟨r%4,Nat.mod_lt _ (by decide)⟩
    ⟨b%4,Nat.mod_lt _ (by decide)⟩ cm
  simp only [difference, Nat.mod_mod] at t
  constructor
  · let i := (difference 4 r b * (m%4))%4
    have e : Nat.ModEq 4 (b+m*i) (b%4+m%4*i) :=
      (Nat.mod_modEq b 4).symm.add ((Nat.mod_modEq m 4).symm.mul_right i)
    exact e.trans (show Nat.ModEq 4 (b%4+m%4*i) r from t)
  · simp [Nat.ModEq, combine]

/-- Lift the offset from twice the integer square root with residues from two
exact integer prefixes. Arguments are the upper prefix first, then the lower. -/
def decodedSum (N m upper lower : ℕ) (_cop : Nat.Coprime 4 m) : ℕ :=
  let base := 2*N.sqrt
  base+combine m (difference 4 (N+1) base) (difference m upper (lower+base))

theorem lift {N m upper lower S : ℕ} (cop : Nat.Coprime 4 m) (mp : 0<m)
    (lo : 2*N.sqrt ≤ S) (hi : S < 2*N.sqrt+4*m)
    (four : Nat.ModEq 4 S (N+1)) (read : Nat.ModEq m upper (lower+S)) :
    decodedSum N m upper lower cop = S := by
  let base := 2*N.sqrt
  let d := S-base
  have total : base+d=S := Nat.add_sub_of_le lo
  let c := combine m (difference 4 (N+1) base) (difference m upper (lower+base))
  have spec := combine_spec cop (difference 4 (N+1) base) (difference m upper (lower+base))
  have h4 : Nat.ModEq 4 d (difference 4 (N+1) base) := by
    apply difference_correct (by decide)
    rw [total]
    exact four.symm
  have hm : Nat.ModEq m d (difference m upper (lower+base)) := by
    apply difference_correct mp
    rw [Nat.add_assoc, total]
    exact read
  have keys : Nat.ModEq (4*m) d c :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h4.trans spec.1.symm, hm.trans spec.2.symm⟩
  have dl : d < 4*m := by change S - 2*N.sqrt < _; omega
  have cl : c < 4*m := by
    let b := difference m upper (lower+base)
    let j := (difference 4 (difference 4 (N+1) base) b * (m%4))%4
    have jb : j ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have cap := Nat.mul_le_mul_left m jb
    have small : b < m := Nat.mod_lt _ mp
    change b + m*j < 4*m
    omega
  change d%(4*m) = c%(4*m) at keys
  rw [Nat.mod_eq_of_lt dl, Nat.mod_eq_of_lt cl] at keys
  change base+c=S
  rwa [←keys]

/-- Product-dependent interval for the sum when both factors are in [L,2L). -/
theorem window {L p q : ℕ} (bottom : L ≤ p) (ord : p ≤ q) (top : q < 2*L) :
    2*(p*q).sqrt ≤ p+q ∧ 5*(p+q) < 10*((p*q).sqrt+1)+L := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ord
  let H := (p*(p+g)).sqrt
  have ls := Nat.sqrt_le (p*(p+g))
  have us := Nat.lt_succ_sqrt (p*(p+g))
  change H*H ≤ _ at ls
  change _ < (H+1)*(H+1) at us
  have gp : g ≤ p := by omega
  have gap := Nat.mul_le_mul_right g gp
  have small : 10*p+4*g < 10*(H+1) := by
    by_contra! opposite
    have sq := Nat.mul_self_le_mul_self opposite
    nlinarith only [sq,us,gap,Nat.zero_le (p*g)]
  constructor
  · apply Nat.mul_self_le_mul_self_iff.mp
    change (2*H)*(2*H) ≤ _
    nlinarith only [ls,Nat.zero_le (g*g)]
  · change 5*(p+(p+g)) < 10*(H+1)+L
    omega

/-- The two measured residues and the product alone are the decoder inputs. -/
def factors (N m upper lower : ℕ) (cop : Nat.Coprime 4 m) : ℕ × ℕ :=
  recoverFromSigma N (N+1+decodedSum N m upper lower cop)

theorem recover {p q m upper lower : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (odd : (p*q)%2=1) (cop : Nat.Coprime 4 m) (mp : 0<m)
    (lo : 2*(p*q).sqrt ≤ p+q) (hi : p+q < 2*(p*q).sqrt+4*m)
    (hu : Nat.ModEq m upper (prefixValue (p*q)))
    (hl : Nat.ModEq m lower (prefixValue (p*q-1))) :
    factors (p*q) m upper lower cop = (p,q) := by
  have total := jump hp hq ord
  rw [total] at hu
  have sum := lift cop mp lo hi (SumIntervalExclusion.sum_congruence odd)
    (hu.trans (hl.symm.add_right (p+q)))
  rw [factors, sum]
  have sig := sigma_semiprime hp hq ord.ne
  rw [show p*q+1+(p+q) = ArithmeticFunction.sigma 1 (p*q) by omega]
  exact recoverFromSigma_correct hp hq ord

def modulus : ℕ := 2^1019-1

theorem modulus_bits : 2^1018 ≤ modulus ∧ modulus < 2^1019 ∧ Nat.Coprime 4 modulus := by decide +kernel

/-- Two exact modular measurements of at most 1,019 bits each suffice for pairs of distinct
1,024-bit primes. Each measurement represents a scalar prefix modulo m. -/
theorem full_size {p q upper lower : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (bottom : 2^1023 ≤ p) (top : q < 2^1024)
    (hu : Nat.ModEq modulus upper (prefixValue (p*q)))
    (hl : Nat.ModEq modulus lower (prefixValue (p*q-1))) :
    factors (p*q) modulus upper lower modulus_bits.2.2 = (p,q) := by
  have band := window bottom ord.le (top.trans_le (by decide : 2^1024 ≤ 2*2^1023))
  have odd (v : ℕ) (prime : v.Prime) (size : 2^1023 ≤ v) : Odd v :=
    prime.odd_of_ne_two (by have := (by decide : 2 < 2^1023); omega)
  have parity := Nat.odd_iff.mp (Odd.mul (odd p hp bottom) (odd q hq (bottom.trans ord.le)))
  have width : 2^1023+10 ≤ 20*modulus := by decide +kernel
  exact recover hp hq ord parity modulus_bits.2.2 (by decide +kernel) band.1
    (by omega) hu hl

set_option maxRecDepth 16384 in
/-- The lower-prefix residue 12 exceeds the upper one 3. The CRT offset is
two and both exact input prefixes have wrapped many times modulo 15. -/
theorem wrapped323 :
    prefixValue 322 = 33087 ∧ prefixValue 323 = 33123 ∧
    prefixValue 322 % 15 = 12 ∧ prefixValue 323 % 15 = 3 ∧
    difference 15 3 12 = 6 ∧ decodedSum 323 15 3 12 (by decide) = 36 ∧
    factors 323 15 3 12 (by decide) = (17,19) ∧ Nat.Prime 17 ∧ Nat.Prime 19 := by
  have low : prefixValue 322 = 33087 := by decide +kernel
  have high : prefixValue 323 = 33123 := by
    have j := jump (by decide : Nat.Prime 17) (by decide : Nat.Prime 19) (by decide)
    change prefixValue 323 = prefixValue 322 + (17+19) at j
    omega
  have lifted : decodedSum 323 15 3 12 (by decide) = 36 :=
    lift (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [low, high, factors, lifted]
  decide +kernel

end PrimeFactors.ModularDivisorPrefix
