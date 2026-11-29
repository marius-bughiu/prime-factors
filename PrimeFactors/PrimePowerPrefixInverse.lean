import PrimeFactors.WedgeParitySupport
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Recovering prime counts from counts of prime powers

At each exponent e, a prime p contributes one term for every positive multiple
of e up to log_p D. Möbius inversion on the exponents counts p exactly once.
All counts in the inversion refer to a common finite sample of possible bases.
-/

namespace PrimeFactors.PrimePowerPrefixInverse
open Finset ArithmeticFunction
open WedgeParitySupport (splitPrimes)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem divisor_sum (k : ℕ) :
    ∑ d∈k.divisors, moebius d = if k=1 then 1 else 0 := by
  rw [←coe_mul_zeta_apply (f:=moebius),moebius_mul_coe_zeta,one_apply]

/-- Inverting the count of multiples inside one finite string of exponents. -/
theorem exponent_identity {L E : ℕ} (le : L≤E) :
    (∑ d∈Ioc 0 E, moebius d*(L/d:ℕ)) = if L=0 then 0 else 1 := by
  have rows (d : ℕ) : moebius d*(L/d:ℕ) =
      ∑ k∈Ioc 0 L, if d∣k then moebius d else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    ring
  have cols (k : ℕ) (hk : k∈Ioc 0 L) :
      (∑ d∈Ioc 0 E, if d∣k then moebius d else 0) = if k=1 then 1 else 0 := by
    obtain ⟨pos,small⟩ := mem_Ioc.mp hk
    have eq : (Ioc 0 E).filter (fun d => d∣k) = k.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,pos.ne'⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 pos,(Nat.le_of_dvd pos h.1).trans (small.trans le)⟩,h.1⟩⟩
    rw [←sum_filter,eq,divisor_sum]
  simp_rw [rows]
  rw [sum_comm,sum_congr rfl cols]
  by_cases z : L=0
  · simp [z]
  · have h : (1:ℕ)∈Ioc 0 L := mem_Ioc.mpr ⟨by decide,Nat.pos_of_ne_zero z⟩
    simp [h,z]

/-- The number of prime powers p^j up to D with exponent divisible by e.
The same definition also works for any finite set of integer bases above one. -/
noncomputable def powersAt (P : Finset ℕ) (D e : ℕ) : ℕ :=
  ∑ p∈P, Nat.log p D/e

/-- Number of positive powers of primes 1 modulo 4 up to the given endpoint. -/
noncomputable def primePowerPrefix (D : ℕ) := powersAt (splitPrimes D) D 1

private theorem restrict_prefix {R D : ℕ} (small : R≤D) :
    powersAt (splitPrimes D) R 1=primePowerPrefix R := by
  have subset : splitPrimes R ⊆ splitPrimes D := by
    intro p hp
    obtain ⟨hr,cond⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans small⟩,cond⟩
  apply (sum_subset subset ?_).symm
  intro p hD hR
  have large : R<p := by
    by_contra! fit
    exact hR (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hD).1).1,fit⟩,
      (mem_filter.mp hD).2⟩)
  simp [Nat.log_of_lt large]

/-- Exact signed inversion, retaining only exponents up to the supplied cap. -/
theorem recover {P : Finset ℕ} {D E : ℕ} (bases : ∀ p∈P,1<p)
    (cap : ∀ p∈P,Nat.log p D≤E) :
    (∑ e∈Ioc 0 E, moebius e*(powersAt P D e:ℤ))=(P.filter (·≤D)).card := by
  simp only [powersAt,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  have cols (p : ℕ) (hp : p∈P) :
      (∑ e∈Ioc 0 E, moebius e*(Nat.log p D/e:ℕ))=if p≤D then 1 else 0 := by
    rw [exponent_identity (cap p hp)]
    have h := bases p hp
    by_cases q : p≤D
    · simp [q,Nat.log_eq_zero_iff,not_lt.mpr q,not_le.mpr h]
    · simp [q,Nat.log_of_lt (lt_of_not_ge q)]
  rw [sum_congr rfl cols,←sum_filter,sum_const,nsmul_eq_mul]
  simp

/-- The reading at e equals the ordinary prime-power count at the integer
e-th root of D. The inequalities certify the root without rounding reals. -/
theorem root_reading {P : Finset ℕ} {e R D : ℕ} (bases : ∀ p∈P,1<p)
    (ep : 0<e) (rp : 0<R) (lo : R^e≤D) (hi : D<(R+1)^e) :
    powersAt P D e=powersAt P R 1 := by
  apply sum_congr rfl
  intro p hp
  have pp := bases p hp
  have dp := (pow_pos rp e).trans_le lo
  rw [Nat.div_one]
  apply le_antisymm
  · apply (Nat.pow_le_iff_le_log pp rp.ne').mp
    apply Nat.le_of_not_gt
    intro bad
    have greater := Nat.pow_le_pow_left (Nat.succ_le_of_lt bad) e
    rw [←pow_mul] at greater
    have small := (Nat.pow_le_iff_le_log pp dp.ne').mpr (Nat.div_mul_le_self (Nat.log p D) e)
    exact (not_le_of_gt (hi.trans_le greater)) small
  · apply (Nat.le_div_iff_mul_le ep).mpr
    apply (Nat.pow_le_iff_le_log pp dp.ne').mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self p rp.ne') e).trans lo

/-- In characteristic two the two possible nonzero Möbius signs coincide. -/
theorem moebius_bit (e : ℕ) :
    (moebius e : ZMod 2) = if Squarefree e then 1 else 0 := by
  classical
  by_cases h : Squarefree e
  · rw [if_pos h]
    rcases moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr h) with u | u
    · rw [u]; norm_num
    · rw [u]; decide
  · rw [if_neg h,moebius_eq_zero_of_not_squarefree h]; norm_num

/-- Counts modulo two at squarefree exponents recover the parity of the prime
count. This extracts an exact bit and still charges the prime-power readings. -/
theorem recover_parity {P : Finset ℕ} {D E : ℕ} (bases : ∀ p∈P,1<p)
    (cap : ∀ p∈P,Nat.log p D≤E) :
    (∑ e∈(Ioc 0 E).filter Squarefree,(powersAt P D e:ZMod 2)) =
      ((P.filter (·≤D)).card:ZMod 2) := by
  classical
  have eq := congrArg (Int.cast : ℤ→ZMod 2) (recover bases cap)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,moebius_bit,ite_mul,one_mul,zero_mul,
    ←sum_filter] at eq
  exact eq

private theorem split_min {p D : ℕ} (h : p∈splitPrimes D) : 5≤p := by
  obtain ⟨_,pr,split⟩ := mem_filter.mp h
  have := pr.two_le
  omega

private theorem filtered (D : ℕ) : (splitPrimes D).filter (·≤D)=splitPrimes D :=
  filter_true_of_mem fun _ hp => (mem_Icc.mp (mem_filter.mp hp).1).2

/-- Parities of split-prime-power counts at certified integer roots recover
the parity of the split-prime count at the top endpoint. -/
theorem split_count_from_prefix {D : ℕ} (roots : ℕ→ℕ)
    (cert : ∀ e∈(Ioc 0 (Nat.log 5 D)).filter Squarefree,
      0<roots e ∧ (roots e)^e≤D ∧ D<(roots e+1)^e) :
    (∑ e∈(Ioc 0 (Nat.log 5 D)).filter Squarefree,
      (primePowerPrefix (roots e):ZMod 2))=((splitPrimes D).card:ZMod 2) := by
  have bases (p : ℕ) (h : p∈splitPrimes D) : 1<p := by have := split_min h; omega
  have inv := recover_parity bases (fun p hp => Nat.log_anti_left (by decide : 1<5) (split_min hp))
    (D:=D)
  rw [filtered] at inv
  refine (sum_congr rfl (fun e he => ?_)).trans inv
  obtain ⟨pos,lo,hi⟩ := cert e he
  have ep := (mem_Ioc.mp (mem_filter.mp he).1).1
  rw [root_reading bases ep pos lo hi,restrict_prefix ((Nat.le_self_pow ep.ne' _).trans lo)]

set_option exponentiation.threshold 8192

/-- Every exponent from 128 onwards needs a cutoff below 65,536 on any
2,048-bit input. Its prime-power count can come from a shared finite table. -/
theorem small_root {D e R : ℕ} (hi : D<2^2048) (large : 128≤e) (root : R^e≤D) :
    R<65536 := by
  by_contra! bad
  have big := (Nat.pow_le_pow_left bad e).trans root
  have power := Nat.pow_le_pow_right (by decide : 0<65536) large
  exact (not_le_of_gt hi) ((by decide +kernel : 2^2048≤65536^128).trans (power.trans big))

/-- Explicit endpoint budgets for the exponent inversion. -/
theorem full_budget {D : ℕ} (size : D<2^2048) :
    Nat.log 5 D≤882 ∧ ((Ioc 0 127).filter Squarefree).card=78 := by
  constructor
  · by_cases z : D=0
    · simp [z]
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow z
        (size.trans_le (by decide +kernel : 2^2048≤5^883)))
  · let good := fun n : ℕ => ¬4∣n ∧ ¬9∣n ∧ ¬25∣n ∧ ¬49∣n ∧ ¬121∣n
    have same : (Ioc 0 127).filter Squarefree = (Ioc 0 127).filter good := by
      ext n
      simp only [mem_filter,Nat.squarefree_iff_prime_squarefree,good]
      apply and_congr_right
      intro mem
      constructor
      · intro h
        exact ⟨h 2 (by decide),h 3 (by decide),h 5 (by decide),h 7 (by decide),h 11 (by decide)⟩
      · rintro ⟨a,b,c,d,e⟩ p prime div
        have upper := (Nat.le_of_dvd (mem_Ioc.mp mem).1 div).trans (mem_Ioc.mp mem).2
        have cap : p≤11 := by
          by_contra! big
          have sq := Nat.mul_self_le_mul_self big
          omega
        interval_cases p <;> norm_num at prime div <;> contradiction
    rw [same]
    decide +kernel

end PrimeFactors.PrimePowerPrefixInverse
