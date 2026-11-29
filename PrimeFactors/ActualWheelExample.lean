import PrimeFactors.ActualWheelNuisance

/-! Actual off-target σ mass in the two residue bins selected at 437.
The finite evaluator checks every matching degree, strips powers of two and
three, and pairs small divisors with their large complements. -/
namespace PrimeFactors.ActualWheelExample
open Finset ActualWheelNuisance DivisorGridControls
open ArithmeticFunction (sigma)

/-- Every complementary divisor above 41 has its partner at most 41 through degree 1748. -/
private noncomputable def divisorSum (d : ℕ) : ℕ := ∑ a ∈ Icc 1 41,
  if a ∣ d then a+(if 41 < d/a then d/a else 0) else 0

private theorem divisorSum_eq {d : ℕ} (pos : 0 < d) (cap : d ≤ 1748) : sigma 1 d = divisorSum d := by
  let small := (Icc 1 41).filter fun a => a ∣ d
  let f (a : ℕ) := (if a ≤ 41 then a else 0) + (if 41 < d/a then d/a else 0)
  have sub : small ⊆ d.divisors := fun _ hm => Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2,pos.ne'⟩
  have keep : ∑ a ∈ small, f a = ∑ a ∈ d.divisors, f a := by
    apply sum_subset sub
    intro a da outside
    have ap := Nat.pos_of_mem_divisors da
    have dv := Nat.dvd_of_mem_divisors da
    have large : 41 < a := by
      by_contra! little
      exact outside (mem_filter.mpr ⟨mem_Icc.mpr ⟨ap,little⟩,dv⟩)
    have short : d/a ≤ 41 := by
      by_contra! bad
      have wide := Nat.mul_le_mul (show 42 ≤ d/a from bad) (show 42 ≤ a from large)
      rw [Nat.div_mul_cancel dv] at wide
      omega
    simp only [f, if_neg (not_le_of_gt large), if_neg (not_lt_of_ge short), Nat.zero_add]
  rw [ArithmeticFunction.sigma_one_apply]
  calc
    _ = ∑ a ∈ d.divisors, f a := by
      simp only [f, sum_add_distrib, Nat.sum_div_divisors d (fun k => if 41 < k then k else 0)]
      rw [←sum_add_distrib]; apply sum_congr rfl; intro a _
      by_cases h : a ≤ 41 <;> simp [h, Nat.lt_of_not_ge]
    _ = ∑ a ∈ small, f a := keep.symm
    _ = divisorSum d := by
      simp only [small, divisorSum, sum_filter]; apply sum_congr rfl; intro a ha
      simp [f, (mem_Icc.mp ha).2]

private noncomputable def strip (p n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,n)
  | k+1 => if p ∣ n then let t := strip p (n/p) k; (t.1+1,t.2) else (0,n)

private noncomputable def core (d : ℕ) := (strip 3 (strip 2 d 11).2 7).2
/-- Check the proposed wheel decomposition, including all endpoint bounds. -/
private def certified (d : ℕ) : Prop :=
  2^(strip 2 d 11).1 * 3^(strip 3 (strip 2 d 11).2 7).1 * core d = d ∧
  0 < core d ∧ core d ≤ 1748 ∧ (core d).Coprime 6 ∧ 0 < d ∧ d ≤ 1748
private noncomputable instance (d : ℕ) : Decidable (certified d) := by unfold certified; infer_instance

private def composite (u : ℕ) : Prop := ∃ a ∈ Icc (2 : ℕ) 41, a<u ∧ a ∣ u
private noncomputable instance (u : ℕ) : Decidable (composite u) := by unfold composite; infer_instance

private theorem recognized {d : ℕ} (ok : certified d) : ¬wheel23 d ↔ composite (core d) := by
  obtain ⟨decomp,pos,cap,cop,_,_⟩ := ok
  have wheel := wheel23_iff_residual (strip 2 d 11).1 (strip 3 (strip 2 d 11).2 7).1 pos cop
  rw [decomp] at wheel
  rw [wheel]; constructor
  · intro h
    have large : 2 ≤ core d := by by_contra! bad; exact h (.inl (by omega))
    have np : ¬(core d).Prime := fun p => h (.inr p)
    have lt := (Nat.not_prime_iff_minFac_lt large).mp np
    have prime := Nat.minFac_prime (show core d ≠ 1 by omega)
    have top : (core d).minFac ≤ 41 := by
      have h := Nat.minFac_sq_le_self pos np
      exact (Nat.le_sqrt'.mpr h).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega)))
    exact ⟨_,mem_Icc.mpr ⟨prime.two_le,top⟩,lt,Nat.minFac_dvd _⟩
  · rintro ⟨a,am,lt,ad⟩ (one|prime)
    · have := (mem_Icc.mp am).1; omega
    · exact lt.ne' ((prime.dvd_iff_eq (by have := (mem_Icc.mp am).1; omega)).mp ad)

private noncomputable def subtotal (m r k : ℕ) : ℕ := ∑ j ∈ range k,
  let d := m*j+r
  if composite (core d) ∧ ¬437 ∣ d then divisorSum d else 0

private theorem evaluate (m r k : ℕ) (mp : 0 < m)
    (grid : (Icc 1 (4*437)).filter (fun d => d%m=r%m) = (range k).image (fun j => m*j+r))
    (ok : ∀ j ∈ range k, certified (m*j+r)) : remaining 437 m r = subtotal m r k := by
  classical
  have split : remaining 437 m r = ∑ d ∈ (Icc 1 (4*437)).filter (fun d => d%m=r%m),
      if ¬wheel23 d ∧ ¬437 ∣ d then sigma 1 d else 0 := by
    simp only [remaining, sum_filter]; apply sum_congr rfl; intro d _
    by_cases h : d%m=r%m <;> simp [h]
  rw [split,grid,sum_image (by intro a _ b _ e; exact Nat.mul_left_cancel mp (Nat.add_right_cancel e))]
  apply sum_congr rfl; intro j hj
  have cert := ok j hj
  simp only [recognized cert, divisorSum_eq cert.2.2.2.2.1 cert.2.2.2.2.2]

/-- Each congruence is enumerated exactly once over the full degree range. -/
theorem bins437 : remaining 437 13 6 = 83496 ∧ remaining 437 12 7 = 83496 := by
  constructor
  · rw [evaluate 13 6 135 (by decide) _ (by decide +kernel)]
    · decide +kernel
    · ext d; simp only [mem_filter,mem_Icc,mem_image,mem_range]
      constructor
      · rintro ⟨⟨_,_⟩,_⟩; exact ⟨d/13,by omega,by omega⟩
      · rintro ⟨j,_,rfl⟩; omega
  · rw [evaluate 12 7 146 (by decide) _ (by decide +kernel)]
    · decide +kernel
    · ext d; simp only [mem_filter,mem_Icc,mem_image,mem_range]
      constructor
      · rintro ⟨⟨_,_⟩,_⟩; exact ⟨d/12,by omega,by omega⟩
      · rintro ⟨j,_,rfl⟩; omega

end PrimeFactors.ActualWheelExample
