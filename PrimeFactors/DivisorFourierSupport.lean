import PrimeFactors.DivisorAliasInterval

/-!
# The finite proper-divisor polynomial as a sum over factor pairs

For every degree bound, the nontrivial ordered factor pairs give exactly the
coefficients of `DivisorAliasInterval.gridPolynomial`. This representation
permits folding the summation region along its diagonal.
-/

namespace PrimeFactors.DivisorFourierSupport
open Finset DivisorAliasInterval
open ArithmeticFunction (sigma)

/-- Ordered proper divisor pairs of n. -/
noncomputable def pairs (n : ℕ) := (n.divisorsAntidiagonal.erase (n,1)).erase (1,n)

theorem mem_pairs {n : ℕ} {x : ℕ×ℕ} (hn : 2≤n) :
    x∈pairs n ↔ 2≤x.1 ∧ 2≤x.2 ∧ x.1*x.2=n := by
  rcases x with ⟨a,b⟩
  simp only [pairs,mem_erase,Nat.mem_divisorsAntidiagonal,Prod.mk.injEq,ne_eq,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨e₁,e₂,mul,ne⟩
    have ap : a≠0 := by intro az; simp [az] at mul; omega
    have bp : b≠0 := by intro bz; simp [bz] at mul; omega
    have a1 : a≠1 := by intro h; subst a; simp at mul; tauto
    have b1 : b≠1 := by intro h; subst b; simp at mul; tauto
    exact ⟨by omega, by omega,mul⟩
  · rintro ⟨ap,bp,mul⟩; exact ⟨by omega,by omega,mul,by omega⟩

theorem coeff_pairs {n : ℕ} (hn : 2≤n) : coeff n= (∑ x∈pairs n,x.1 : ℕ) := by
  have nmem : (n,1)∈n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,by omega⟩
  have omem : (1,n)∈n.divisorsAntidiagonal.erase (n,1) := by
    apply mem_erase.mpr
    exact ⟨by simp; omega, Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,by omega⟩⟩
  have one := (n.divisorsAntidiagonal.erase (n,1)).sum_erase_add Prod.fst omem
  have self := n.divisorsAntidiagonal.sum_erase_add Prod.fst nmem
  change (∑ x∈pairs n,x.1) + 1 = _ at one
  change _ + n = _ at self
  have all := Nat.sum_divisorsAntidiagonal (n:=n) (fun x _ => x)
  change (∑ x∈n.divisorsAntidiagonal,x.1)=∑ x∈n.divisors,x at all
  rw [coeff,ArithmeticFunction.sigma_one_apply]
  omega

/-- The proper factor pairs contributing to degrees 2 through D. -/
noncomputable def support (D : ℕ) := (Icc 2 D).biUnion pairs

theorem mem_support {x : ℕ×ℕ} {D : ℕ} :
    x∈support D ↔ 2≤x.1 ∧ 2≤x.2 ∧ x.1*x.2≤D := by
  constructor
  · intro h
    obtain ⟨k,km,xm⟩ := mem_biUnion.mp h
    obtain ⟨lo,hi⟩ := mem_Icc.mp km
    obtain ⟨a,b,prod⟩ := (mem_pairs lo).mp xm
    exact ⟨a,b,prod ▸ hi⟩
  · rintro ⟨a,b,prod⟩
    have low : 2≤x.1*x.2 := a.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact mem_biUnion.mpr ⟨x.1*x.2,mem_Icc.mpr ⟨low,prod⟩,(mem_pairs low).mpr ⟨a,b,rfl⟩⟩

theorem grid_support (N m : ℕ) (z : ℂ) :
    gridPolynomial N m z = ∑ x∈support (m*N),(x.1:ℂ)*z^(x.1*x.2) := by
  rw [gridPolynomial,support,sum_biUnion]
  · apply sum_congr rfl
    intro n nm
    have low := (mem_Icc.mp nm).1
    rw [coeff_pairs low]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro x xm
    rw [((mem_pairs low).mp xm).2.2]
  · intro i im j jm ne
    apply disjoint_left.mpr
    intro x ix jx
    exact ne (((mem_pairs (mem_Icc.mp im).1).mp ix).2.2.symm.trans
      ((mem_pairs (mem_Icc.mp jm).1).mp jx).2.2)

end PrimeFactors.DivisorFourierSupport
