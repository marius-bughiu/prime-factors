import PrimeFactors.DegreeCarryGap
import PrimeFactors.ResidueAlignedDegreeDecoder
import PrimeFactors.ResidueAlignedDegreeMeasurement

/-! A public product-index order yields three candidates even at high
polynomial degree if the two primes have the specified common residue. -/
namespace PrimeFactors.ResidueAlignedDegreeRecovery

open Polynomial CubicHasseSeparation ResidueAlignedDegreeMeasurement ResidueAlignedDegreeDecoder
open scoped Polynomial

private theorem from_local {p q h k m D : ℕ} [Fact q.Prime] (hm:2≤m)
    (pa:p=m*h+1) (qa:q=m*k+1) (diff:p≠q) (band:p<2*q) (F : ℤ[X])
    (deg:(reduction F q).natDegree=m+1)
    (observed:(localPoly m F q p).degree=(D:WithBot ℕ)) : p∈candidates m (p*q) D := by
  have pm : p-1=m*h:=by omega
  have index : (p-1)/m=h:=by rw [pm,Nat.mul_div_cancel_left _ (by omega)]
  have short : h<q:=by have z:=Nat.mul_le_mul_right h hm;omega
  rw [local_degree,index,pm] at observed
  split_ifs at observed with vanishes
  · simp at observed
  have live : hasseDeriv (m*h) ((reduction F q)^h)≠0:=by
    intro zero;rw [zero,degree_zero] at observed;simp at observed
  have bounds:=DegreeCarryGap.degree (reduction F q) deg (by omega) short
    (by simpa only [Nat.add_sub_cancel] using live)
  dsimp only at bounds
  simp only [Nat.add_sub_cancel,DegreeCarryGap.cap,←pm] at bounds
  have ord:=natDegree_eq_of_degree_eq_some observed
  rw [←pm] at ord
  rw [ord] at bounds
  exact inverse (by omega) pa qa diff band bounds.1 (by have z:=bounds.2.1;omega) bounds.2.2

/-- All expressions to test depend only on m, the product and the measured
order. The prime residue assumption is an input promise. -/
theorem inverse_order {p q h k m D : ℕ} [Fact p.Prime] [Fact q.Prime] (hm:2≤m)
    (po:Odd p) (qo:Odd q) (pa:p=m*h+1) (qa:q=m*k+1) (diff:p≠q)
    (pq:p<2*q) (qp:q<2*p) (F : ℤ[X])
    (dp:(reduction F p).natDegree=m+1) (dq:(reduction F q).natDegree=m+1)
    (s : ℤ) (meas:measured m F (p*q) s=(D:WithBot ℕ)) :
    p∈candidates m (p*q) D ∨ q∈candidates m (p*q) D := by
  rw [exact_peak hm po qo pa qa diff pq qp F dp.le dq.le] at meas
  rcases le_total (localPoly m F p q).degree (localPoly m F q p).degree with left|right
  · rw [max_eq_right left] at meas
    exact Or.inl (from_local hm pa qa diff pq F dq meas)
  · rw [max_eq_left right] at meas
    exact Or.inr (by simpa only [Nat.mul_comm q p] using from_local hm qa pa diff.symm qp F dp meas)

/-- The residue promise already gives a direct trial-divisor list. Even
without using the lower endpoint from balance, there are at most as many
trial indices as orders in the public measurement window. -/
theorem smaller_index {p q h m : ℕ} (hm:0<m) (pa:p=m*h+1) (prime:p.Prime) (lt:p<q) :
    h∈Finset.Icc 1 ((p*q).sqrt/m) ∧ (Finset.Icc 1 ((p*q).sqrt/m)).card≤cutoff m (p*q) := by
  have ps : p≤(p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  have size : h≤(p*q).sqrt/m := (Nat.le_div_iff_mul_le hm).mpr
    (by rw [Nat.mul_comm];omega)
  have hp : h≠0:=by intro z;simp [z] at pa;have :=prime.one_lt;omega
  refine ⟨Finset.mem_Icc.mpr ⟨by omega,size⟩,?_⟩
  rw [Nat.card_Icc];simp only [Nat.add_sub_cancel]
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt (by omega))

end PrimeFactors.ResidueAlignedDegreeRecovery
