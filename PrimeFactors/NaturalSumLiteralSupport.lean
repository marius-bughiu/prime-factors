import PrimeFactors.PlusGridNaturalSum
import PrimeFactors.PlusGridMaskTermCost

/-! # Direct integer positions used by a mask for the natural sum bit

Translate a parity mask from the recursive site ordering to the
geometric ordering at width 32K, then apply the direct-support bound. -/

namespace PrimeFactors.NaturalSumLiteralSupport

open Finset HalfIndicatorKernel PlusGridAffineCoordinates PlusGridAffineSpan PlusGridNaturalSum
noncomputable def lowerMask (d : ℕ) (w : ℕ → Bit) (b : ℕ) : Bit := by
  classical
  exact if h:∃ i,i<2^d ∧ site d i=b then w (2*Classical.choose h) else 0

private theorem lower_at (d : ℕ) (w : ℕ → Bit) {i : ℕ} (hi : i<2^d) :
    lowerMask d w (site d i)=w (2*i) := by
  have h : ∃ j,j<2^d ∧ site d j=site d i := ⟨i,hi,rfl⟩
  have spec:=Classical.choose_spec h
  rw [lowerMask,dif_pos h]
  rw [site_inj d (mem_range.mpr spec.1) (mem_range.mpr hi) spec.2]

private theorem group_lanes (K : ℕ) (g : ℕ → Bit) :
    (∑ b∈range (8*K),if b%8=1 ∨ b%8=7 then g b else 0) =
      ∑ k∈range K,(g (8*k+1)+g (8*k+7)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp [sum_range_succ,Nat.add_mod,Nat.add_assoc]

/-- A representing mask in the proof's ordering gives exactly the
literal geometric weighted prefix sum on every input vector. -/
theorem geometric {d n : ℕ} (one : n%8=1) {w : ℕ → Bit} {c : Bit} (fits : Fits (d+2) n w c)
    (f : ℕ → Bit) :
    PlusGridAffineSpan.weighted (d+2) w f =
      PlusGridMaskTermCost.weighted (2^d) (lowerMask (d+1) w) f := by
  let m:=lowerMask (d+1) w
  let H:=width (d+1)
  let g (b : ℕ) := m b*f b+(1+m b)*f (H-b)
  have shape : H=16*2^d := by dsimp [H,width]; rw [pow_succ]; ring
  have same:=opposite_siblings one fits
  have row (i : ℕ) (hi : i<2^(d+1)) :
      w (2*i)*f (site (d+1) i)+w (2*i+1)*f (H-site (d+1) i) = g (site (d+1) i) := by
    have sib:=same i hi
    have partner : w (2*i+1)=1+w (2*i) := by linear_combination sib - CharTwo.add_self_eq_zero (w (2*i))
    simp [g,m,lower_at _ _ hi,partner]
  calc
    _ = ∑ i∈range (2^(d+1)),g (site (d+1) i) := by
      rw [PlusGridAffineSpan.weighted,weighted_eq,weighted_eq,←sum_add_distrib]
      exact sum_congr rfl (fun i hi=>row i (mem_range.mp hi))
    _ = ∑ b∈PlusGridNewtonInversion.sample (d+1),g b := by
      rw [←sites_eq,sum_image (site_inj _)]
    _ = ∑ k∈range (2^d),(g (8*k+1)+g (8*k+7)) := by
      rw [PlusGridNewtonInversion.sample,sum_filter]
      have lim : HalfIndicatorKernel.H (d+1+1)/2=8*2^d := by
        dsimp [HalfIndicatorKernel.H]; rw [pow_succ,pow_succ]; omega
      rw [lim,group_lanes]
    _ = _ := by
      unfold PlusGridMaskTermCost.weighted
      apply sum_congr rfl
      intro k _
      change g (8*k+1)+g (8*k+7) =
        m (8*k+1)*f (8*k+1)+m (8*k+7)*f (8*k+7)+
        (1+m (8*k+1))*f (16*2^d-(8*k+1))+
        (1+m (8*k+7))*f (16*2^d-(8*k+7))
      simp only [g,shape]
      abel

/-- After all equal-index cancellations in the literal Jacobi expansion,
a mask fitting the oriented sum bit still uses at least K·⌊6N/(32K)⌋
integer positions. The constant affine offset is handled separately. -/
theorem literal_support {d n : ℕ} (one : n%8=1) {w : ℕ → Bit} {c : Bit}
    (fits : Fits (d+2) n w c) (N : ℕ) :
    let K:=2^d
    let m:=lowerMask (d+1) w
    PlusGridAffineSpan.weighted (d+2) w
        (fun b => (JacobiEighthParity.characterSum N (PlusGridMaskTermCost.edge N K b):Bit)) =
      ∑ t∈PlusGridMaskTermCost.support N K m,(jacobiSym t N:Bit) ∧
    K*(6*N/(32*K)) ≤ (PlusGridMaskTermCost.support N K m).card := by
  dsimp only
  exact ⟨(geometric one fits _).trans (PlusGridMaskTermCost.jacobi_expansion ..),
    PlusGridMaskTermCost.direct_support ..⟩

end PrimeFactors.NaturalSumLiteralSupport
