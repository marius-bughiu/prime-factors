import PrimeFactors.DivisorPrefixParity
import Mathlib.Data.Nat.Squarefree

/-! # Inverting the square and twice-square parity kernel

Dirichlet convolution is taken in the ring of arithmetic functions over the
two-element field. Each local obstruction has only one nonconstant inverse
coefficient, at exponent one for 2 and exponent two for an odd prime.
-/

namespace PrimeFactors.WedgeParityInverse

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

abbrev BitFunction := ArithmeticFunction (ZMod 2)

/-- The positive integers where the divisor sum is odd are exactly the
squares and twice-squares. -/
noncomputable def kernel : BitFunction := (sigma 1 : ArithmeticFunction ℕ)

theorem kernel_support {n : ℕ} (pos : 0<n) :
    kernel n=1 ↔ ∃ s : ℕ, n=s^2 ∨ n=2*s^2 := by
  change ((sigma 1 n:ℕ):ZMod 2)=1 ↔ _
  rw [←Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff]
  have h := DivisorPrefixParity.odd_sigma pos
  rw [Nat.odd_iff] at h
  change sigma 1 n % 2=1 ↔ _
  rw [h]
  constructor
  · rintro (⟨s,hs⟩ | ⟨s,hs⟩)
    · exact ⟨s,Or.inl (by simpa [pow_two] using hs)⟩
    · exact ⟨s,Or.inr (by simpa [pow_two] using hs)⟩
  · rintro ⟨s,h | h⟩
    · exact Or.inl ⟨s,by simpa [pow_two] using h⟩
    · exact Or.inr ⟨s,by simpa [pow_two] using h⟩

private theorem kernel_mult : kernel.IsMultiplicative := isMultiplicative_sigma.natCast

private theorem kernel_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    kernel (p^e) = if p=2 ∨ e%2=0 then 1 else 0 := by
  change ((sigma 1 (p^e):ℕ):ZMod 2)=_
  rw [sigma_one_apply_prime_pow hp,Nat.cast_sum]
  simp only [Nat.cast_pow]
  rcases hp.eq_two_or_odd with rfl | odd
  · rw [sum_range_succ']
    simp [show (2:ZMod 2)=0 by decide]
  · have h : (p:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff p 1 2).mpr odd
    have ne : p≠2 := by omega
    simp only [h,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,ne,false_or]
    split_ifs with he
    · exact (ZMod.natCast_eq_natCast_iff _ 1 2).mpr (by unfold Nat.ModEq; omega)
    · exact (ZMod.natCast_eq_natCast_iff _ 0 2).mpr (by unfold Nat.ModEq; omega)

/-- The unique permitted positive exponent in an inverse coefficient. -/
def degree (p : ℕ) : ℕ := if p=2 then 1 else 2

private noncomputable def factor (p e : ℕ) : ZMod 2 := if e=0 ∨ e=degree p then 1 else 0

/-- The multiplicative extension of the local coefficients 1+x at 2 and
1+x² at each odd prime. -/
noncomputable def inverse : BitFunction :=
  ⟨fun n => if n=0 then 0 else n.factorization.prod factor,by simp⟩

private theorem inverse_mult : inverse.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [inverse],?_⟩
  intro m n hm hn cop
  simp only [inverse,coe_mk,if_neg hm,if_neg hn,if_neg (mul_ne_zero hm hn),
    Nat.factorization_mul_of_coprime cop]
  exact Finsupp.prod_add_index_of_disjoint cop.disjoint_primeFactors factor

theorem inverse_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    inverse (p^e) = if e=0 ∨ e=degree p then 1 else 0 := by
  simp only [inverse,coe_mk,if_neg (pow_ne_zero _ hp.ne_zero),hp.factorization_pow]
  rw [Finsupp.prod_single_index (by simp [factor])]
  rfl

private theorem div_pow {p e j : ℕ} (hp : p.Prime) (le : j≤e) : p^e / p^j = p^(e-j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,Nat.mul_div_cancel_left _ (pow_pos hp.pos _),Nat.add_sub_cancel_left]

private theorem local_cancel {p e : ℕ} (hp : p.Prime) (ep : 0<e) :
    (inverse*kernel) (p^e)=0 := by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => inverse i * kernel j),
    Nat.sum_divisors_prime_pow hp]
  have term (j : ℕ) (hj : j∈range (e+1)) :
      inverse (p^j)*kernel (p^e/p^j) =
      (if j=0 then kernel (p^e) else 0) + (if j=degree p then kernel (p^(e-degree p)) else 0) := by
    rw [inverse_prime_power hp,div_pow hp (by have := mem_range.mp hj; omega)]
    have positive : 0<degree p := by unfold degree; split <;> decide
    by_cases hz : j=0
    · subst j
      simp [positive.ne]
    · by_cases he : j=degree p
      · subst j
        simp [hz]
      · simp [he,hz]
  rw [sum_congr rfl term,sum_add_distrib]
  simp only [sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true]
  by_cases two : p=2
  · subst p
    simp [degree,kernel_pow hp,show 1<e+1 by omega,show (1+1:ZMod 2)=0 by decide]
  · have de : degree p=2 := if_neg two
    rw [de,kernel_pow hp]
    by_cases enough : 2<e+1
    · rw [if_pos enough,kernel_pow hp]
      have h : (e-2)%2=e%2 := by omega
      rw [h]
      by_cases he : e%2=0 <;> simp [two,he,show (1+1:ZMod 2)=0 by decide]
    · have he : e=1 := by omega
      simp [enough,he,two]

/-- Dirichlet convolution with the explicit inverse leaves only n=1. -/
theorem inverse_mul_kernel : inverse*kernel=1 := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (inverse_mult.mul kernel_mult) _ isMultiplicative_one).mpr
  intro p e hp
  cases e with
  | zero => simp [(inverse_mult.mul kernel_mult).map_one]
  | succ e => rw [local_cancel hp (by omega),one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt (by omega)))]

/-- Any distribution can be recovered from its convolution with the kernel. -/
theorem recover {signals readings : BitFunction} (observed : readings = kernel*signals) :
    inverse*readings=signals := by rw [observed,←mul_assoc,inverse_mul_kernel,one_mul]

private theorem one_iff_nonzero (v : ZMod 2) : v=1 ↔ v≠0 := by
  exact (by decide +kernel : ∀ x : ZMod 2, x=1 ↔ x≠0) v

private theorem allowed {n : ℕ} (hn : n≠0) :
    inverse n=1 ↔ ∀ p, n.factorization p=0 ∨ n.factorization p=degree p := by
  rw [one_iff_nonzero]
  change (if n=0 then 0 else n.factorization.prod factor)≠0 ↔ _
  rw [if_neg hn,Finsupp.prod_ne_zero_iff]
  constructor
  · intro all p
    by_cases h : n.factorization p=0
    · exact Or.inl h
    · have f := all p (Finsupp.mem_support_iff.mpr h)
      by_contra! bad
      simp [factor,bad] at f
  · intro all p _
    simp [factor,all p]

private theorem forward_of_allowed {n : ℕ} (hn : n≠0)
    (all : ∀ p, n.factorization p=0 ∨ n.factorization p=degree p) : kernel n=1 := by
  rw [kernel_mult.multiplicative_factorization kernel hn,Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_eq_one
  intro p hp
  rw [kernel_pow (Nat.prime_of_mem_primeFactors hp)]
  rcases all p with h | h
  · simp [h]
  · by_cases two : p=2 <;> simp [h,degree,two]

/-- Only odd squarefree square roots occur in the inverse mask. Both the
square and its double contribute once. -/
theorem inverse_support {n : ℕ} (pos : 0<n) :
    inverse n=1 ↔ ∃ t : ℕ, Odd t ∧ Squarefree t ∧ (n=t^2 ∨ n=2*t^2) := by
  rw [allowed pos.ne']
  constructor
  · intro all
    obtain ⟨t,shape⟩ := (kernel_support pos).mp (forward_of_allowed pos.ne' all)
    have tn : t≠0 := by rintro rfl; simp at shape; omega
    have le (p : ℕ) : 2*t.factorization p ≤ n.factorization p := by
      rcases shape with h | h
      · simp [h,Nat.factorization_pow]
      · simp [h,Nat.factorization_mul (by decide : 2≠0) (pow_ne_zero 2 tn),Nat.factorization_pow]
    have small (p : ℕ) := all p
    have atTwo : t.factorization 2=0 := by
      have h := le 2
      have k := small 2
      simp [degree] at k
      omega
    have odd : Odd t := by
      have h : ¬2∣t := by
        simpa [Nat.factorization_eq_zero_iff,Nat.prime_two,tn] using atTwo
      exact Nat.odd_iff.mpr (by omega)
    refine ⟨t,odd,Nat.squarefree_of_factorization_le_one tn ?_,shape⟩
    intro p
    have h := le p
    have k := small p
    unfold degree at k
    split at k <;> omega
  · rintro ⟨t,odd,sf,shape⟩ p
    have tz : t.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
      (by have := Nat.odd_iff.mp odd; omega)
    have small := sf.natFactorization_le_one p
    rcases shape with rfl | rfl
    · simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      by_cases two : p=2
      · subst p; simp [tz]
      · simp only [degree,if_neg two]; omega
    · simp only [Nat.factorization_mul (by decide : 2≠0) (pow_ne_zero 2 sf.ne_zero),
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        Nat.prime_two.factorization,Finsupp.single_apply]
      by_cases two : p=2
      · subst p; simp [tz,degree]
      · simp only [degree,if_neg two,if_neg (Ne.symm two),zero_add]; omega

/-- Prefix of an arbitrary two-valued distribution, inclusive of D. -/
noncomputable def partialSum (f : BitFunction) (D : ℕ) : ZMod 2 := ∑ n∈Icc 1 D, f n

private theorem multiples {d : ℕ} (dp : 0<d) (g : BitFunction) (D : ℕ) :
    (∑ n∈Icc 1 D, if d∣n then g (n/d) else 0) = partialSum g (D/d) := by
  have eq : (Icc 1 D).filter (fun n => d∣n) = (Icc 1 (D/d)).image (fun k => d*k) := by
    ext n
    simp only [mem_filter,mem_image,mem_Icc]
    constructor
    · rintro ⟨⟨pn,nd⟩,k,rfl⟩
      exact ⟨k,⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt pn)),
        (Nat.le_div_iff_mul_le dp).mpr ((Nat.mul_comm ..).trans_le nd)⟩,rfl⟩
    · rintro ⟨k,⟨pk,kd⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos dp pk,(Nat.mul_comm ..).trans_le ((Nat.le_div_iff_mul_le dp).mp kd)⟩,dvd_mul_right ..⟩
  rw [←sum_filter,eq,sum_image (by intro _ _ _ _ h; exact Nat.eq_of_mul_eq_mul_left dp h),partialSum]
  simp only [Nat.mul_div_cancel_left _ dp]

theorem prefix_convolution (f g : BitFunction) (D : ℕ) :
    partialSum (f*g) D = ∑ d∈Icc 1 D, f d * partialSum g (D/d) := by
  have row (n : ℕ) (hn : n∈Icc 1 D) : (f*g) n =
      ∑ d∈Icc 1 D, if d∣n then f d * g (n/d) else 0 := by
    rw [←sum_filter,mul_apply,Nat.sum_divisorsAntidiagonal (fun d k => f d*g k)]
    have eq : n.divisors=(Icc 1 D).filter (fun d => d∣n) := by
      ext d
      simp only [Nat.mem_divisors,mem_filter,mem_Icc]
      obtain ⟨np,nd⟩ := mem_Icc.mp hn
      exact ⟨fun ⟨dv,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos dv np,(Nat.le_of_dvd np dv).trans nd⟩,dv⟩,
        fun h => ⟨h.2,Nat.ne_of_gt np⟩⟩
    rw [eq]
  unfold partialSum
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro d hd
  change _ = f d * partialSum g (D/d)
  rw [←multiples (mem_Icc.mp hd).1 g D,mul_sum]
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp

/-- The recovered inclusive prefix queries the observed prefixes at floor D/n
only for n in the explicit odd-squarefree mask. -/
theorem recover_prefix {signals readings : BitFunction} (obs : readings=kernel*signals) (D : ℕ) :
    partialSum signals D = ∑ n ∈ (Icc 1 D).filter (fun n => ∃ t : ℕ, Odd t ∧ Squarefree t ∧
      (n=t^2 ∨ n=2*t^2)), partialSum readings (D/n) := by
  rw [←recover obs,prefix_convolution,sum_filter]
  apply sum_congr rfl
  intro n hn
  have iff := inverse_support (mem_Icc.mp hn).1
  split_ifs with h
  · rw [iff.mpr h,one_mul]
  · have z : inverse n=0 := by
      by_contra nz
      exact h (iff.mp ((one_iff_nonzero _).mpr nz))
    rw [z,zero_mul]

end PrimeFactors.WedgeParityInverse
