import PrimeFactors.WedgeParityInverse
import PrimeFactors.PrimePowerPrefixInverse

/-! # Split-prime-power parity from strict-wedge readings

Removing the square and twice-square multiplicities recovers one contribution
per positive power of every split prime. The right side uses the strict
two-square wedge at inclusive quotient cutoffs. The geometric identification
has precisely the Jacobi premise of the forward shell theorem.
-/

namespace PrimeFactors.WedgePrimePowerReadout

open Finset WedgeParitySupport WedgeParityInverse DivisorPrefixModFour ArithmeticFunction
open scoped Classical

/-- Point mass for each split prime power in the fixed finite list of bases
and exponents. Its values up to D suffice for every quotient query below. -/
private noncomputable def levels (D : ℕ) : BitFunction :=
  ⟨fun n => if n=0 then 0 else ∑ p∈splitPrimes D, ∑ j∈Icc 1 (Nat.log 2 D),
    if n=p^j then 1 else 0,by simp⟩

private theorem level_row {n D : ℕ} (np : 0<n) (le : n≤D) :
    (kernel*levels D) n=(shellSupport n:ZMod 2) := by
  have row (d : ℕ) (hd : d∈n.divisors) :
      levels D d * kernel (n/d) =
        ∑ p∈splitPrimes D, ∑ j∈Icc 1 (Nat.log 2 D), if d=p^j then kernel (n/d) else 0 := by
    simp only [levels,coe_mk,if_neg (Nat.pos_of_mem_divisors hd).ne',sum_mul,ite_mul,zero_mul,one_mul]
  rw [mul_comm,mul_apply,Nat.sum_divisorsAntidiagonal (fun d k => levels D d * kernel k),
    sum_congr rfl row,sum_comm,shell_as_powers np le,Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq',powerTerm,Nat.mem_divisors]
  have pp := (mem_filter.mp hp).2.1.pos
  by_cases dv : p^j∣n
  · have kp := Nat.div_pos (Nat.le_of_dvd np dv) (pow_pos pp j)
    have iff := (kernel_support kp).trans (empty_kernel_iff kp).symm
    by_cases hit : oddKernel (n/p^j)=∅
    · simp [dv,np.ne',hit,iff.mpr hit]
    · have z := (by decide +kernel : ∀ x : ZMod 2, x≠1 → x=0) _ (fun h => hit (iff.mp h))
      simp [dv,np.ne',hit,z]
  · simp [dv]

private theorem wedge_reading (jacobi : JacobiTwoSquares) {D d : ℕ} (le : d≤D) :
    partialSum (kernel*levels D) d=((wedge d).card:ZMod 2) := by
  have modEq := (ZMod.natCast_eq_natCast_iff ..).mpr (support_prefix jacobi d)
  rw [Nat.cast_sum] at modEq
  unfold partialSum
  exact (sum_congr rfl (fun n hn => level_row (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans le))).trans modEq.symm

private theorem level_total (D : ℕ) :
    partialSum (levels D) D=((∑ p∈splitPrimes D, Nat.log p D:ℕ):ZMod 2) := by
  by_cases z : D=0
  · subst D; simp [partialSum,splitPrimes]
  unfold partialSum
  have row (n : ℕ) (hn : n∈Icc 1 D) :
      levels D n = ∑ p∈splitPrimes D, ∑ j∈Icc 1 (Nat.log 2 D), if n=p^j then 1 else 0 := by
    simp [levels,(Nat.ne_of_gt (mem_Icc.mp hn).1)]
  rw [sum_congr rfl row,sum_comm,Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  have pp := (mem_filter.mp hp).2.1
  rw [sum_comm]
  simp only [sum_ite_eq',mem_Icc]
  have eq : (Icc 1 (Nat.log 2 D)).filter (fun j => 1≤p^j ∧ p^j≤D) = Icc 1 (Nat.log p D) := by
    ext j
    have mono : Nat.log p D ≤ Nat.log 2 D := Nat.log_anti_left (by decide : 1<2) pp.two_le
    simp only [mem_filter,mem_Icc,Nat.pow_le_iff_le_log pp.one_lt z]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,h.2.trans mono⟩,pow_pos pp.pos _,h.2⟩⟩
  rw [←sum_filter,eq,sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one,Nat.add_sub_cancel]

/-- Sum the measured wedge parities at the quotient cutoffs retained by
the inverse support theorem. -/
noncomputable def wedgeRead (D : ℕ) : ZMod 2 :=
  ∑ n ∈ (Icc 1 D).filter (fun n => ∃ t : ℕ, Odd t ∧ Squarefree t ∧
    (n=t^2 ∨ n=2*t^2)), ((wedge (D/n)).card:ZMod 2)

/-- The parity of the number of positive split-prime powers up to D equals
the sum of wedge parities at the explicit inverse-mask quotient cutoffs. -/
theorem wedge_power_prefix (jacobi : JacobiTwoSquares) (D : ℕ) :
    (PrimePowerPrefixInverse.primePowerPrefix D:ZMod 2) = wedgeRead D := by
  simp only [PrimePowerPrefixInverse.primePowerPrefix,PrimePowerPrefixInverse.powersAt,Nat.div_one]
  rw [←level_total D,recover_prefix (signals:=levels D) rfl,wedgeRead]
  exact sum_congr rfl (fun n _ => wedge_reading jacobi (Nat.div_le_self D n))

/-- Exponent Möbius inversion removes the repeated powers, yielding the parity
of the number of split primes themselves from the same wedge readings. -/
theorem split_from_wedges (jacobi : JacobiTwoSquares) {D : ℕ} (roots : ℕ→ℕ)
    (cert : ∀ e∈(Ioc 0 (Nat.log 5 D)).filter Squarefree,
      0<roots e ∧ (roots e)^e≤D ∧ D<(roots e+1)^e) :
    (∑ e∈(Ioc 0 (Nat.log 5 D)).filter Squarefree, wedgeRead (roots e)) =
      ((splitPrimes D).card:ZMod 2) := by
  simpa only [wedge_power_prefix jacobi] using PrimePowerPrefixInverse.split_count_from_prefix roots cert

end PrimeFactors.WedgePrimePowerReadout
