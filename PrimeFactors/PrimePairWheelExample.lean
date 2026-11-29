import PrimeFactors.WideResiduePrimeSupply
import PrimeFactors.WheelCoreCollision

/-! An unconditional complete two-band example. The lower band selects residue
1 modulo 13 and the upper band selects the target residue 9. The twelve products
share the target's entire wheel column for all bin weights. -/
namespace PrimeFactors.PrimePairWheelExample
open Finset WideResiduePrimeSupply WheelCoreCollision

abbrev target : ℕ := 4207078963
abbrev width : ℕ := 512

noncomputable def lowerPrimes : Finset ℕ := {62869, 62921, 63103, 63311}
noncomputable def upperPrimes : Finset ℕ := {63839, 64151, 64333}
noncomputable def products : Finset ℕ := (lowerPrimes ×ˢ upperPrimes).image fun pair => pair.1*pair.2

theorem target_certificate : Nat.Prime 64853 ∧ Nat.Prime 64871 ∧
    64853*64871 = target ∧ target.sqrt = 64861 ∧ target % 13 = 9 := by
  refine ⟨by norm_num, by norm_num, by decide, ?_, by decide⟩
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))

/-- The prime lists are exhaustive in (62813,63325] and (63837,64349]
under their respective residue conditions. Each band has forty candidate
quotients, and each `norm_num` primality decision produces a kernel proof. -/
theorem prime_lists :
    inBand 13 1 (target.sqrt-4*width) width = lowerPrimes ∧
    inBand 13 (target%13) (target.sqrt-2*width) width = upperPrimes := by
  rw [target_certificate.2.2.2.1, target_certificate.2.2.2.2]
  constructor
  · ext r
    rw [mem_band]
    change (r.Prime ∧ r%13=1 ∧ 62813<r ∧ r≤63325) ↔ r ∈ lowerPrimes
    constructor
    · rintro ⟨prime,res,lo,hi⟩
      obtain ⟨k, rfl⟩ : ∃ k, r = 1+13*k := ⟨r/13, by omega⟩
      have kl : 4832 ≤ k := by omega
      have ku : k ≤ 4871 := by omega
      interval_cases k <;> norm_num [lowerPrimes] at prime ⊢
    · simp only [lowerPrimes, mem_insert, mem_singleton]
      rintro (rfl|rfl|rfl|rfl) <;> norm_num
  · ext s
    rw [mem_band]
    change (s.Prime ∧ s%13=9 ∧ 63837<s ∧ s≤64349) ↔ s ∈ upperPrimes
    constructor
    · rintro ⟨prime,res,lo,hi⟩
      obtain ⟨k, rfl⟩ : ∃ k, s = 9+13*k := ⟨s/13, by omega⟩
      have kl : 4910 ≤ k := by omega
      have ku : k ≤ 4949 := by omega
      interval_cases k <;> norm_num [upperPrimes] at prime ⊢
    · simp only [upperPrimes, mem_insert, mem_singleton]
      rintro (rfl|rfl|rfl) <;> norm_num

/-- The Cartesian product has twelve different integer products. -/
theorem counts : lowerPrimes.card = 4 ∧ upperPrimes.card = 3 ∧ products.card = 12 := by
  decide +kernel

private theorem pairs_checked : ∀ r ∈ lowerPrimes, ∀ s ∈ upperPrimes,
    r.Prime ∧ s.Prime ∧ 2^15 ≤ r ∧ r < s ∧ s < 2^16 ∧
    (r*s).Coprime target ∧ (r*s).Coprime 6 ∧ 4*target < 5*(r*s) ∧ r*s < target ∧
    Nat.ModEq 13 (r*s) target := by
  intro r hr s hs
  have rp := (mem_band.mp (prime_lists.1.symm ▸ hr)).1
  have sp := (mem_band.mp (prime_lists.2.symm ▸ hs)).1
  refine ⟨rp, sp, ?_⟩
  have bounded : ∀ u ∈ lowerPrimes, ∀ v ∈ upperPrimes,
      2^15 ≤ u ∧ u < v ∧ v < 2^16 ∧ (u*v).Coprime target ∧ (u*v).Coprime 6 ∧
      4*target < 5*(u*v) ∧ u*v < target ∧ Nat.ModEq 13 (u*v) target := by decide +kernel
  exact bounded r hr s hs

/-- Each of these products uses two distinct 16-bit primes and shares neither
prime factor with the target. Its column agrees for every chosen bin weighting. -/
theorem every_product {R : Type*} [Semiring R] {x : ℕ} (hx : x ∈ products) :
    (∃ r ∈ lowerPrimes, ∃ s ∈ upperPrimes,
      r.Prime ∧ s.Prime ∧ 2^15 ≤ r ∧ r < s ∧ s < 2^16 ∧ x = r*s) ∧
    x.Coprime target ∧ x.Coprime 6 ∧ 4*target < 5*x ∧ x < target ∧ Nat.ModEq 13 x target ∧
    ∀ w : ℕ → R, column target 13 x w = column target 13 target w := by
  obtain ⟨⟨r,s⟩,pair,rfl⟩ := mem_image.mp hx
  obtain ⟨rm,sm⟩ := mem_product.mp pair
  obtain ⟨rp,sp,lb,lt,ub,avoid,cop,low,high,cong⟩ := pairs_checked r rm s sm
  exact ⟨⟨r,rm,s,sm,rp,sp,lb,lt,ub,rfl⟩,avoid,cop,low,high,cong,
    equal_columns low high.le cong⟩

end PrimeFactors.PrimePairWheelExample
