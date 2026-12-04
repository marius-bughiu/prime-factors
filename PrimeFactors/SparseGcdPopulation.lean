import PrimeFactors.SparseFactorWeightPopulation

/-! # Gcd tests with sparse candidates of the factors' common bit width

A positive candidate below twice either prime has no room for a
nontrivial multiple of that prime. The public menu constructs candidates
of exactly this width from the product alone. -/

namespace PrimeFactors.SparseGcdPopulation

open Finset PublicSparseCarryMenu MixedPrefixSample SparseFactorWeightPopulation
open private PrimeFactors.SparseProductPositions.word PrimeFactors.SparseProductPositions.sum_range
  from PrimeFactors.SparseProductPositions
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues
open scoped Classical

/-- Every candidate has the public top bit and uses no higher bit. -/
theorem menu_width {N D W x : ℕ} (mem : x ∈ menu N D W) :
    2 ^ top N ≤ x ∧ x < 2 ^ (top N + 1) := by
  obtain ⟨w,_,candidate⟩ := mem_biUnion.mp mem
  obtain ⟨s,hs,rfl⟩ := mem_image.mp candidate
  have interior := (mem_powersetCard.mp hs).1
  let t := insert 0 (insert (top N) s)
  have sub : t ⊆ range (top N + 1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp
    rcases mem_insert.mp hi with rfl | hi
    · simp
    exact (mem_inter.mp (mem_sdiff.mp (interior hi)).1).2
  change 2 ^ top N ≤ ∑ i ∈ t, 2^i ∧ (∑ i ∈ t, 2^i) < 2 ^ (top N+1)
  constructor
  · exact single_le_sum (f:=fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _)
      (mem_insert_of_mem (mem_insert_self ..) : top N ∈ t)
  · have le := sum_le_sum_of_subset_of_nonneg sub (f:=fun i => (2:ℕ)^i)
        (fun _ _ _ => Nat.zero_le _)
    have total := PrimeFactors.SparseProductPositions.sum_range (top N+1)
    exact le.trans_lt (by rw [← total]; exact Nat.lt_succ_self _)

/-- Below twice a divisor of N, a positive candidate has gcd equal to
that divisor exactly when the candidate itself equals the divisor. -/
theorem gcd_eq_iff {p N x : ℕ} (factor : p ∣ N) (positive : 0 < x)
    (small : x < 2*p) : N.gcd x = p ↔ x = p := by
  constructor
  · intro eq
    exact Nat.eq_of_dvd_of_lt_two_mul positive.ne' (eq ▸ Nat.gcd_dvd_right N x) small
  · rintro rfl
    exact Nat.gcd_eq_right factor

/-- For two primes in a common dyadic interval, a word in that interval
returns a proper gcd exactly when it is a proper divisor. -/
theorem same_width {h p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 2^h ≤ p) (ql : 2^h ≤ q) (xl : 2^h ≤ x) (xu : x < 2^(h+1)) :
    (1 < (p*q).gcd x ∧ (p*q).gcd x < p*q) ↔ (1 < x ∧ x < p*q ∧ x ∣ p*q) := by
  have pos := (Nat.two_pow_pos h).trans_le xl
  rw [pow_succ] at xu
  constructor
  · rintro ⟨large,small⟩
    have cases := (PrimeFactors.mem_semiprime_divisors hp hq).mp
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left (p*q) x,(Nat.mul_pos hp.pos hq.pos).ne'⟩)
    have eq : x=(p*q).gcd x := by
      rcases cases with eq | eq | eq | eq
      · omega
      · exact ((gcd_eq_iff (dvd_mul_right p q) pos (by omega)).mp eq).trans eq.symm
      · exact ((gcd_eq_iff (dvd_mul_left q p) pos (by omega)).mp eq).trans eq.symm
      · omega
    exact ⟨eq ▸ large,eq ▸ small,eq ▸ Nat.gcd_dvd_left (p*q) x⟩
  · rintro ⟨large,small,dvd⟩
    simpa only [Nat.gcd_eq_right dvd] using And.intro large small

/-- Products on which some menu candidate yields a proper gcd for some
carry budget, allowing every possible budget on the same product. -/
noncomputable def gcdHits (w : ℕ) (s : Finset (ℕ×ℕ)) := s.filter fun z =>
  ∃ D x : ℕ, x ∈ menu (z.1*z.2) D w ∧ 1 < (z.1*z.2).gcd x ∧ (z.1*z.2).gcd x < z.1*z.2

attribute [local irreducible] gcdHits directHits eligible ordered primes sample

theorem same_hits (w : ℕ) (s : Finset (ℕ×ℕ)) (sub : s⊆ordered fun _ => True) :
    gcdHits w s = directHits w s := by
  ext ⟨p,q⟩
  simp only [gcdHits,directHits,mem_filter]
  apply and_congr_right
  intro pair
  obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp (sub pair)
  rw [primes,mem_filter,mem_Ico] at P Q
  have bound : 2*X = 2^(1023+1) := by decide +kernel
  have h := balanced_top (h:=1023) P.1.1 Q.1.1 (P.1.2.trans_eq bound) (Q.1.2.trans_eq bound)
  apply exists_congr
  intro D
  apply exists_congr
  intro x
  apply and_congr_right
  intro mem
  have width := menu_width mem
  rw [h] at width
  exact same_width P.2 Q.2 P.1.1 Q.1.1 width.1 width.2

/-- For all carry budgets together, fewer than one in 2^980 eligible
prime products yields a proper gcd with a public four-bit menu word. -/
theorem gcd_four : 2^980*(gcdHits 4 eligible).card < eligible.card ∧
    2^980*(gcdHits 4 (ordered fun _ => True)).card < (ordered fun _ => True).card := by
  have sorted : eligible ⊆ ordered (fun _ => True) := by
    rw [eligible,sample]
    exact filter_subset ..
  rw [same_hits 4 _ sorted,same_hits 4 _ Subset.rfl]
  exact direct_four

end PrimeFactors.SparseGcdPopulation
